module

public import Solution.Excess

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {x y : ℝ}

theorem Interior.delay_nonneg (H : R.Interior L) (x : ℝ) (j : ℕ) :
    0 ≤ R.delayCost L x j := (H.delay_bounds (x := x) le_rfl j).1

theorem Interior.delay_sum (H : R.Interior L) (x : ℝ) : Summable (R.delayCost L x) :=
  .of_nonneg_of_le (H.delay_nonneg x) (fun j => (H.delay_bounds (x := x) le_rfl j).2)
    ((summable_geometric_of_lt_one R.dailyDecay_mem.1 R.dailyDecay_mem.2).mul_left _)

theorem Interior.wait_cont (H : R.Interior L) : Continuous (R.waitCost L) := by
  rw [continuous_iff_continuousAt]
  intro x
  let B := |x|+1
  have ht : ContinuousOn (R.waitCost L) (Icc (-B) B) := by
    refine continuousOn_tsum (f := fun j x => R.delayCost L x j)
      (fun j => (H.delay_cont j).continuousOn)
      ((summable_geometric_of_lt_one R.dailyDecay_mem.1 R.dailyDecay_mem.2).mul_left
        (R.waitGap L (-B) * Real.exp B)) (fun j y hy => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (H.delay_nonneg _ _)]
    exact (H.delay_bounds (abs_le.mpr hy) j).2
  exact ht.continuousAt (Icc_mem_nhds (by unfold B; linarith [neg_abs_le x])
    (by unfold B; linarith [le_abs_self x]))

theorem Interior.wait_anti (H : R.Interior L) : Antitone (R.waitCost L) := by
  intro x y hxy
  apply (H.delay_sum y).tsum_le_tsum _ (H.delay_sum x)
  intro j
  exact integral_mono (R.words_integrable (H.gap_cont.comp
    (continuous_const (y := y) |>.add (R.cont_X j))))
    (R.words_integrable (H.gap_cont.comp (continuous_const (y := x) |>.add (R.cont_X j))))
    (fun w => H.gap_anti (add_le_add_left hxy _))

theorem wait_zero (h : R.edge L ≤ x) : R.waitCost L x = 0 := by
  have hh (j : ℕ) : R.delayCost L x j = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [R.words_ae j] with w hw
    exact waitGap_zero (h.trans (le_add_of_nonneg_right (R.X_mem j hw).1))
  simp [waitCost,hh]

theorem Interior.wait_rec (H : R.Interior L) (x : ℝ) :
    R.waitCost L x = R.waitGap L x + ∫ D, R.waitCost L (x + ∑ i, D i) ∂R.day := by
  have he : R.delayCost L x 0 = R.waitGap L x := congrFun (R.convolve_zero (R.waitGap L)) x
  rw [waitCost,(H.delay_sum x).tsum_eq_zero_add,he]
  congr 1
  let F := fun (j : ℕ) (D : R.Vec) => R.delayCost L (x + ∑ i, D i) j
  have hs : Summable (fun j => ∫ D, ‖F j D‖ ∂R.day) := by
    have heq (j) : (∫ D, ‖F j D‖ ∂R.day) = R.delayCost L x (j+1) := by
      simp only [F,Real.norm_eq_abs,abs_of_nonneg (H.delay_nonneg _ _),H.delay_succ]
    simp_rw [heq]
    exact (summable_nat_add_iff 1).mpr (H.delay_sum x)
  exact (tsum_congr (H.delay_succ x)).trans
    (integral_tsum_of_summable_integral_norm (F := F) (fun j =>
      R.day_integrable ((H.delay_cont j).comp (by fun_prop))) hs)

end OWMR.Retail
