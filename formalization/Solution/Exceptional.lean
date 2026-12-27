module

public import Solution.Marginal

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Asymptotics

variable (R : Retail)

theorem little_EZ {δ : ℝ} (hδ : δ ∈ Ioo 0 R.d) (k : ℕ)
    {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᶠ L in atTop, ‖f L‖ ≤ M * (L : ℝ)^k * R.rare L (R.d-δ)) :
    f =o[atTop] R.EZ := by
  obtain ⟨C,hC,h⟩ := R.rare_EZ_bound hδ (k+1)
  have ht : Tendsto (fun L : ℕ => M*C/(L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [hf, eventually_gt_atTop 0, ht.eventually (gt_mem_nhds he)] with L hL hl hu
  have hp : 0 < (L : ℝ) := by exact_mod_cast hl
  have ha := (div_le_div_iff₀ (R.EZ_pos L) (pow_pos hp _)).mp (h L hl)
  rw [pow_succ] at ha
  have hb := mul_le_mul_of_nonneg_left ha hM
  rw [Real.norm_eq_abs (R.EZ L), abs_of_pos (R.EZ_pos _)]
  refine hL.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu.le (R.EZ_pos _).le))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  convert hb using 1 <;> ring

theorem Z_large {δ : ℝ} (hδ : 0 < δ) {L : ℕ} {w : Fin L → R.Vec}
    (h : δ < R.Z L w) : R.T L w ≤ R.d - δ := by
  rw [R.Z_eq, lt_max_iff] at h
  exact le_sub_comm.mp (h.resolve_right (not_lt.mpr hδ.le)).le

theorem measurable_Z_large (δ : ℝ) (L : ℕ) : MeasurableSet {w | δ < R.Z L w} :=
  measurableSet_lt measurable_const (R.cont_Z L).measurable

theorem exceptional {δ M : ℝ} (hδ : δ ∈ Ioo 0 R.d) (hM : 0 ≤ M)
    (F : (L : ℕ) → (Fin L → R.Vec) → ℝ)
    (h : ∀ L, ∀ᵐ w ∂R.words L, ‖F L w‖ ≤ M) :
    (fun L => ∫ w in {w | δ < R.Z L w}, F L w ∂R.words L) =o[atTop] R.EZ := by
  apply R.little_EZ hδ 0 hM
  refine Eventually.of_forall fun L => ?_
  rw [pow_zero, mul_one, ← integral_indicator (R.measurable_Z_large δ L), rare,
    mul_comm M, ← smul_eq_mul, ← integral_indicator_const M (R.measurable_rare L _)]
  apply norm_integral_le_of_norm_le
    ((integrable_const _).indicator (R.measurable_rare L _))
  filter_upwards [h L] with w hw
  by_cases hz : w ∈ {w | δ < R.Z L w}
  · rw [indicator_of_mem hz, indicator_of_mem
      (show w ∈ {w | R.T L w ≤ R.d-δ} from R.Z_large hδ.1 hz)]
    exact hw
  · rw [indicator_of_notMem hz, norm_zero]
    exact indicator_nonneg (fun _ _ => hM) _

theorem loss_mem (L : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    R.marginalLoss L z ∈ Icc 0 (R.Hmin + R.Pmin) := R.marginal_mem _ hz

theorem loss_integrable (L : ℕ) :
    Integrable (fun w => R.marginalLoss L (R.Z L w)) (R.words L) :=
  (integrable_const _).sub (R.integrable_B L _)

theorem exceptional_loss {δ : ℝ} (hδ : δ ∈ Ioo 0 R.d) :
    (fun L => ∫ w in {w | δ < R.Z L w}, R.marginalLoss L (R.Z L w) ∂R.words L)
      =o[atTop] R.EZ := by
  refine R.exceptional hδ R.range_pos.le _ fun L => Eventually.of_forall fun w => ?_
  have h := R.loss_mem L (R.Z_nonneg L w)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem exceptional_Z {δ : ℝ} (hδ : δ ∈ Ioo 0 R.d) :
    (fun L => ∫ w in {w | δ < R.Z L w}, R.Z L w ∂R.words L) =o[atTop] R.EZ := by
  refine R.exceptional hδ R.d_pos.le _ fun L => (R.words_ae L).mono fun w hw => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (R.Z_nonneg L w)]
  exact R.Z_le hw

end OWMR.Retail
