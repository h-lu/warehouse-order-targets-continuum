module

public import Solution.Exceptional

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Asymptotics

variable (R : Retail)

theorem small_error {k ε δ : ℝ} {L : ℕ} (hk : 0 < k) (he : 0 < ε)
    (h : ∀ z ∈ Ioc 0 δ, |R.marginalLoss L z / z - k| ≤ ε) :
    ‖(∫ w, R.marginalLoss L (R.Z L w) ∂R.words L) - k * R.EZ L‖ ≤
      ε * R.EZ L + ((∫ w in {w | δ < R.Z L w}, R.marginalLoss L (R.Z L w) ∂R.words L)
      + k * ∫ w in {w | δ < R.Z L w}, R.Z L w ∂R.words L) := by
  have hs := R.measurable_Z_large δ L
  have hi := R.loss_integrable L
  have hz := R.integrable_Z L
  rw [EZ, ← integral_const_mul k, ← integral_sub hi (hz.const_mul k),
    ← integral_const_mul ε, ← integral_indicator hs, ← integral_indicator hs,
    ← integral_const_mul k, ← integral_add (hi.indicator hs) ((hz.indicator hs).const_mul k)]
  erw [← integral_add (hz.const_mul ε)
      ((hi.indicator hs).add ((hz.indicator hs).const_mul k))]
  apply norm_integral_le_of_norm_le ((hz.const_mul ε).add
    ((hi.indicator hs).add ((hz.indicator hs).const_mul k)))
  refine Eventually.of_forall fun w => ?_
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hz0 := R.Z_nonneg L w
  by_cases hw : w ∈ {w | δ < R.Z L w}
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    have hl := (R.loss_mem L hz0).1
    exact (abs_sub_le_iff.mpr ⟨by linarith [mul_nonneg hk.le hz0, mul_nonneg he.le hz0],
      by linarith [mul_nonneg he.le hz0]⟩)
  rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero, add_zero, add_zero]
  rcases hz0.eq_or_lt with h0 | hp
  · simp [← h0, marginalLoss]
  · have hb := mul_le_mul_of_nonneg_right (h _ ⟨hp,le_of_not_gt hw⟩) hp.le
    rwa [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne'] at hb

theorem first_equivalent {f : Fin R.n → ℝ → ℝ} (hf : R.LocalY f) :
    IsEquivalent atTop R.threshold (fun L => R.kappa f * R.EZ L) := by
  have hk := R.kappa_pos hf
  refine IsLittleO.const_mul_right hk.ne' ?_
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨δ,hδ,hd⟩ := R.small_loss hf _ (half_pos hc)
  have ht := ((R.exceptional_loss hδ).add
    ((R.exceptional_Z hδ).const_mul_left (R.kappa f))).bound (half_pos hc)
  filter_upwards [hd,ht,R.root_proof.2.2] with L hL he hr
  rw [Pi.sub_apply, hr.2.2.1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (R.EZ_pos L)] at he
  rw [Real.norm_eq_abs (R.EZ L), abs_of_pos (R.EZ_pos L)]
  refine (R.small_error hk (half_pos hc) hL).trans ?_
  exact (add_le_add le_rfl ((le_abs_self _).trans he)).trans (le_of_eq (by ring))

theorem threshold_equivalent_proof : R.thresholdEquivalentGoal :=
  ⟨fun _ hδ => ⟨R.exceptional_loss hδ, R.exceptional_Z hδ⟩, fun _ => R.first_equivalent⟩

end OWMR.Retail
