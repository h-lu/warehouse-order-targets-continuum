module

public import Solution.Pool

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem deriv_G_low {y : ℝ} (hy : y ≤ R.U (-R.Pmin)) :
    deriv R.G y = -R.Pmin := by
  obtain ⟨_, hs, hd⟩ := R.common_low hy
  exact (R.common_pool hs hd).2.1.deriv

theorem deriv_G_high {y : ℝ} (hy : R.U R.Hmin ≤ y) :
    deriv R.G y = R.Hmin := by
  obtain ⟨_, hs, hd⟩ := R.common_high hy
  exact (R.common_pool hs hd).2.1.deriv

theorem G_low {y : ℝ} (hy : y ≤ R.U (-R.Pmin)) :
    R.G y = R.G (R.U (-R.Pmin)) - R.Pmin*(y - R.U (-R.Pmin)) := by
  have h := R.G_support y (R.U (-R.Pmin))
  have g := R.G_support (R.U (-R.Pmin)) y
  rw [R.deriv_G_low hy] at h
  rw [R.deriv_G_U R.price_low] at g
  linarith

theorem G_high {y : ℝ} (hy : R.U R.Hmin ≤ y) :
    R.G y = R.G (R.U R.Hmin) + R.Hmin*(y - R.U R.Hmin) := by
  have h := R.G_support y (R.U R.Hmin)
  have g := R.G_support (R.U R.Hmin) y
  rw [R.deriv_G_high hy] at h
  rw [R.deriv_G_U R.price_high] at g
  linarith

theorem U_deriv_G_middle {y : ℝ} (hy : y ∈ Icc (R.U (-R.Pmin)) (R.U R.Hmin)) :
    R.U (deriv R.G y) = y := by
  obtain ⟨l, hl, rfl⟩ := R.U_range hy
  rw [R.deriv_G_U hl]

theorem U_deriv_G (y : ℝ) :
    R.U (deriv R.G y) = max (R.U (-R.Pmin)) (min (R.U R.Hmin) y) := by
  rcases le_total y (R.U (-R.Pmin)) with h|h
  · rw [R.deriv_G_low h, min_eq_right (h.trans R.U_lt.le), max_eq_left h]
  rcases le_total (R.U R.Hmin) y with g|g
  · rw [R.deriv_G_high g, min_eq_left g, max_eq_right R.U_lt.le]
  rw [min_eq_right g, max_eq_right h, R.U_deriv_G_middle ⟨h,g⟩]

@[fun_prop] theorem cont_deriv_G : Continuous (deriv R.G) := by
  rw [← continuousOn_univ]
  refine continuous_via_inverse R.cont_U R.U_strict.injOn (fun x _ => R.deriv_G_mem x) ?_
  exact ((continuous_const.max (continuous_const.min continuous_id)).continuousOn).congr
    (fun x _ => R.U_deriv_G x)

theorem deriv_G_strict : StrictMonoOn (deriv R.G) (Icc (R.U (-R.Pmin)) (R.U R.Hmin)) := by
  intro x hx y hy hxy
  apply lt_of_le_of_ne (R.deriv_G_mono hxy.le)
  intro h
  exact hxy.ne ((R.U_deriv_G_middle hx).symm.trans ((congrArg R.U h).trans
    (R.U_deriv_G_middle hy)))

theorem deriv_G_lt {l y : ℝ} (hl : l ∈ R.prices) (hp : -R.Pmin < l) (hy : y < R.U l) :
    deriv R.G y < l := by
  apply (R.U_strict.lt_iff_lt (R.deriv_G_mem y) hl).mp
  rw [R.U_deriv_G]
  exact max_lt (R.U_strict R.price_low hl hp) (lt_of_le_of_lt (min_le_right _ _) hy)

theorem pooled_marginal {y : ℝ} {x : R.Vec} (hx : R.Pooled y x) (i : Fin R.n) :
    deriv (R.Gi i) (x i) = deriv R.G y := by
  apply deriv_of_support (R.diff_Gi i _).hasDerivAt
  intro z
  have h := R.G_compare hx i (y+(z-x i))
  rw [add_sub_cancel_left, add_sub_cancel] at h
  have g := R.G_support y (y+(z-x i))
  rw [add_sub_cancel_left] at g
  linarith

theorem pooled_unique {l : ℝ} (hl : l ∈ R.prices)
    {x : R.Vec} (hx : R.Pooled (R.U l) x) : x = fun i => R.u i l := by
  have he (i : Fin R.n) : deriv (R.Gi i) (x i) = l :=
    (R.pooled_marginal hx i).trans (R.deriv_G_U hl)
  rcases hl.1.eq_or_lt with h|h
  · have hle (i : Fin R.n) (_ : i ∈ Finset.univ) : x i ≤ R.u i l := by
      have hi := (h.symm.trans_lt R.price_lt).trans_le (R.Hmin_le i)
      exact le_of_not_gt fun hg => (R.price_lt_deriv i hl hi hg).ne (he i).symm
    funext i
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hx.1 i (Finset.mem_univ _)
  · have hle (i : Fin R.n) (_ : i ∈ Finset.univ) : R.u i l ≤ x i := by
      have hi := lt_of_le_of_lt (neg_le_neg (R.Pmin_le i)) h
      exact le_of_not_gt fun hg => (R.deriv_lt_price i hl hi hg).ne (he i)
    funext i
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hx.1.symm i (Finset.mem_univ _)).symm

theorem pooling : R.poolingGoal :=
  ⟨R.cont_U, R.U_strict, R.convex_G, R.diff_G, R.cont_deriv_G, R.deriv_G_strict,
    fun y => ⟨(R.pool_facts y).1, R.deriv_G_mem y, fun _ => R.G_le,
      fun _ => R.pooled_marginal, fun h => ⟨R.G_low h, R.deriv_G_low h⟩,
      fun h => ⟨R.G_high h, R.deriv_G_high h⟩⟩,
    fun _ hl => ⟨R.deriv_G_U hl, R.pooled_U hl, fun _ => R.pooled_unique hl⟩⟩

end OWMR.Retail
