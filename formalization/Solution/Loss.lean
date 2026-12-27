module

public import Solution.Slopes

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) (i : Fin R.n)

theorem loss_nonneg (x : ℝ) : 0 ≤ R.loss i x :=
  add_nonneg (mul_nonneg (R.positive i).2.1.le (le_max_right _ _))
    (mul_nonneg (R.positive i).2.2.le (le_max_right _ _))

@[fun_prop] theorem cont_loss : Continuous (R.loss i) := by unfold loss; fun_prop

theorem loss_lip (x y : ℝ) :
    |R.loss i x - R.loss i y| ≤ (R.H i + R.P i) * |x-y| := by
  have h := (R.positive i).2
  unfold loss
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos h.1, abs_of_pos h.2]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) h.1.le)
    (mul_le_mul_of_nonneg_left (by simpa only [neg_sub_neg, abs_sub_comm y x] using abs_max_sub_max_le_abs (-x) (-y) 0) h.2.le)

theorem integrable_loss (y : ℝ) :
    Integrable (fun z => R.loss i (y-z)) (R.retailLaw i) :=
  integrable_compact_ae isCompact_Icc (R.retail_ae i) (by fun_prop)

theorem Gi_nonneg (y : ℝ) : 0 ≤ R.Gi i y := integral_nonneg fun _ => R.loss_nonneg _ _

theorem hasDerivAt_Gi (y : ℝ) :
    HasDerivAt (R.Gi i) ((R.H i + R.P i) * R.F i y - R.P i) y := by
  let I := (Iic y).indicator (1 : ℝ → ℝ)
  have hI : Integrable I (R.retailLaw i) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  let g := fun z => (R.H i + R.P i) * I z - R.P i
  have hg : Integrable g (R.retailLaw i) :=
    (hI.const_mul _).sub (integrable_const _)
  have he : (∫ z, g z ∂R.retailLaw i) = (R.H i + R.P i) * R.F i y - R.P i := by
    unfold g
    rw [integral_sub (hI.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one measurableSet_Iic, integral_const, probReal_univ, one_smul]
    rfl
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun x z => R.loss i (x-z)) (bound := fun _ => R.H i + R.P i)
    (F' := g) (μ := R.retailLaw i) univ_mem
    (Eventually.of_forall fun x => (R.integrable_loss i x).aestronglyMeasurable)
    (R.integrable_loss i y) hg.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards with z
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x t
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_pos
      (add_pos (R.positive i).2.1 (R.positive i).2.2)]
    simpa [sub_sub_sub_cancel_right] using R.loss_lip i (x-z) (t-z)
  · filter_upwards [ae_avoid y] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · have hd := ((hasDerivAt_id' y).sub_const z).const_mul (R.H i)
      have eq : g z = R.H i * 1 := by simp [g, I, h.le]
      rw [eq]
      apply hd.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with x hx
      have hp := sub_nonneg.mpr (show z < x from hx).le
      simp only [loss, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), mul_zero, add_zero]
    · have hd := ((hasDerivAt_id' y).sub_const z).neg.const_mul (R.P i)
      have eq : g z = R.P i * (-1) := by simp [g, I, not_le.mpr h]
      rw [eq]
      apply hd.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with x hx
      have hp := sub_nonpos.mpr (show x < z from hx).le
      simp only [loss, max_eq_right hp, max_eq_left (neg_nonneg.mpr hp), mul_zero, zero_add, Pi.neg_apply]

theorem diff_Gi : Differentiable ℝ (R.Gi i) :=
  fun y => (R.hasDerivAt_Gi i y).differentiableAt

@[fun_prop] theorem cont_Gi : Continuous (R.Gi i) := (R.diff_Gi i).continuous

theorem deriv_Gi (y : ℝ) : deriv (R.Gi i) y = (R.H i + R.P i) * R.F i y - R.P i :=
  (R.hasDerivAt_Gi i y).deriv

@[fun_prop] theorem cont_deriv_Gi : Continuous (deriv (R.Gi i)) := by
  simp_rw [funext (R.deriv_Gi i)]
  fun_prop

theorem deriv_Gi_mono : Monotone (deriv (R.Gi i)) := by
  intro x y h
  rw [R.deriv_Gi, R.deriv_Gi]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (R.F_mono i h)
    (add_pos (R.positive i).2.1 (R.positive i).2.2).le) _

theorem deriv_Gi_strict : StrictMonoOn (deriv (R.Gi i)) (Icc 0 (R.endpoint i)) := by
  intro x hx y hy h
  rw [R.deriv_Gi, R.deriv_Gi]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left (R.F_strict i hx hy h)
    (add_pos (R.positive i).2.1 (R.positive i).2.2)) _

theorem convex_Gi : ConvexOn ℝ univ (R.Gi i) :=
  Monotone.convexOn_univ_of_deriv (R.diff_Gi i) (R.deriv_Gi_mono i)

theorem strict_Gi : StrictConvexOn ℝ (Icc 0 (R.endpoint i)) (R.Gi i) :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) (R.cont_Gi i).continuousOn
    ((R.deriv_Gi_strict i).mono interior_subset)

theorem deriv_Gi_low {x : ℝ} (hx : x ≤ 0) : deriv (R.Gi i) x = -R.P i := by
  have h0 : R.F i x = 0 :=
    le_antisymm ((R.F_mono i hx).trans (R.F_zero i).le) measureReal_nonneg
  simp [R.deriv_Gi, h0]

theorem deriv_Gi_high {x : ℝ} (hx : R.endpoint i ≤ x) : deriv (R.Gi i) x = R.H i := by
  have h1 : R.F i x = 1 :=
    le_antisymm (by simpa only [probReal_univ, F] using (measureReal_mono (μ := R.retailLaw i)
      (subset_univ (Iic x)))) ((R.F_end i).symm.le.trans (R.F_mono i hx))
  simp [R.deriv_Gi, h1]

theorem coercive_Gi : Tendsto (R.Gi i) (cocompact ℝ) atTop :=
  convex_coercive (R.convex_Gi i) (R.diff_Gi i 0).hasDerivAt
    (R.diff_Gi i (R.endpoint i)).hasDerivAt
    (by rw [R.deriv_Gi_low i le_rfl]; exact neg_lt_zero.mpr (R.positive i).2.2)
    (by rw [R.deriv_Gi_high i le_rfl]; exact (R.positive i).2.1)

end OWMR.Retail
