module

public import Solution.Cutoff
public import Obligations.Rare
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem T_eq (L : ℕ) (w : Fin L → R.Vec) :
    R.T L w = (L : ℝ) * R.total - R.X L w := by
  simp [T, X, Finset.sum_sub_distrib]

theorem Z_eq (L : ℕ) (w : Fin L → R.Vec) :
    R.Z L w = max (R.d - R.T L w) 0 := by
  rw [R.T_eq, Z, edge, sub_sub_eq_add_sub, sub_add_eq_add_sub]

@[fun_prop] theorem cont_T (L : ℕ) : Continuous (R.T L) := by
  unfold T
  fun_prop

@[fun_prop] theorem cont_short : Continuous R.short := by
  unfold short
  fun_prop

theorem T_nonneg {L : ℕ} {w : Fin L → R.Vec} (hw : w ∈ R.wordBox L) :
    0 ≤ R.T L w := by
  rw [R.T_eq]
  exact sub_nonneg.mpr (R.X_mem L hw).2

theorem Z_nonneg (L : ℕ) (w : Fin L → R.Vec) : 0 ≤ R.Z L w := le_max_right _ _

theorem Z_le {L : ℕ} {w : Fin L → R.Vec} (hw : w ∈ R.wordBox L) : R.Z L w ≤ R.d := by
  rw [R.Z_eq]
  exact max_le (sub_le_self _ (R.T_nonneg hw)) R.d_pos.le

theorem integrable_Z (L : ℕ) : Integrable (R.Z L) (R.words L) :=
  R.words_integrable (R.cont_Z L)

theorem EZ_pos (L : ℕ) : 0 < R.EZ L :=
  (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (R.Z_nonneg L))
    (R.integrable_Z L)).mpr ((R.mass_Z_pos L).trans_le
      (measure_mono fun _ h => (ne_of_gt h)))

theorem rare_zero (r : ℝ) : R.rare 0 r = if 0 ≤ r then 1 else 0 := by
  by_cases h : 0 ≤ r <;> simp [rare, T, h]

theorem rare_nonneg (L : ℕ) (r : ℝ) : 0 ≤ R.rare L r := measureReal_nonneg

theorem measurable_rare (L : ℕ) (r : ℝ) : MeasurableSet {w | R.T L w ≤ r} :=
  measurableSet_le (R.cont_T L).measurable measurable_const

theorem short_zero : R.day {D | R.short D = 0} = 0 :=
  measure_mono_null (fun _ h => (sub_eq_zero.mp h).symm) (R.day_sum_null R.total)

theorem short_nonneg {D : R.Vec} (h : D ∈ R.box) : 0 ≤ R.short D :=
  sub_nonneg.mpr (Finset.sum_le_sum fun i _ => h.2 i)

theorem short_pos_ae : ∀ᵐ D ∂R.day, 0 < R.short D := by
  filter_upwards [R.day_ae, (ae_iff.mpr (by simpa using R.short_zero) : ∀ᵐ D ∂R.day, ¬R.short D = 0)]
    with D h hn
  exact lt_of_le_of_ne (R.short_nonneg h) (Ne.symm hn)

theorem stream_words {L : ℕ} {f : Fin L → ℕ} (hf : Function.Injective f) :
    R.stream.map (fun D j => D (f j)) = R.words L := by
  exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => R.day) hf).trans
    (Measure.infinitePi_eq_pi _)

theorem laplace_mem {t : ℝ} (ht : 0 < t) : R.laplace t ∈ Ioo 0 1 := by
  let f := fun D => Real.exp (-t * R.short D)
  have hc : Continuous f := by unfold f; fun_prop
  have hi := R.day_integrable hc
  constructor
  · have h := integral_strict_event (integrable_const (0 : ℝ)) hi
      (Eventually.of_forall fun D => (Real.exp_pos _).le)
      (show 0 < R.day univ by simp) (fun _ _ => Real.exp_pos _)
    simpa [laplace, f] using h
  · have h0 : (0 : R.Vec) ∈ R.day.support := by
      rw [R.day_support]
      exact ⟨le_rfl, R.A_nonneg⟩
    have h := integral_strict_support hi (integrable_const (1 : ℝ))
      (R.short_pos_ae.mono fun D h => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) h.le))
      hc continuous_const h0 (Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (by simpa [short] using R.total_pos)))
    simpa [laplace, f] using h

theorem laplace_limit : Tendsto R.laplace atTop (𝓝 0) := by
  have he : (∫ _ : R.Vec, (0 : ℝ) ∂R.day) = 0 := by simp
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t D => Real.exp (-t * R.short D)) (fun _ => 1)
    (Eventually.of_forall fun t => (show Continuous _ by fun_prop).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [R.short_pos_ae] with D h
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) h.le)
  · filter_upwards [R.short_pos_ae] with D h
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_mul_const h)

theorem laplace_words (L : ℕ) (t : ℝ) :
    (∫ w, Real.exp (-t * R.T L w) ∂R.words L) = R.laplace t ^ L := by
  simp_rw [T, Finset.mul_sum, Real.exp_sum]
  simpa [laplace, words, short] using integral_fintype_prod_eq_prod
    (μ := fun _ : Fin L => R.day) (fun _ D => Real.exp (-t * R.short D))

theorem rare_le (L : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    R.rare L r ≤ Real.exp (t*r) * R.laplace t ^ L := by
  rw [rare, ← integral_indicator_one (R.measurable_rare L r),
    ← R.laplace_words, ← integral_const_mul]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator (R.measurable_rare L r))
    (R.words_integrable (by fun_prop)) ?_
  intro w
  dsimp only
  by_cases h : R.T L w ≤ r
  · rw [indicator_of_mem (show w ∈ {w | R.T L w ≤ r} from h), Pi.one_apply,
      ← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  · rw [indicator_of_notMem (show w ∉ {w | R.T L w ≤ r} from h)]
    positivity

end OWMR.Retail
