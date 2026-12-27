module

public import Solution.Quantile

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem price_lt : -R.Pmin < R.Hmin :=
  (neg_lt_zero.mpr R.Pmin_pos).trans R.Hmin_pos

theorem price_low : -R.Pmin ∈ R.prices := left_mem_Icc.mpr R.price_lt.le
theorem price_high : R.Hmin ∈ R.prices := right_mem_Icc.mpr R.price_lt.le

theorem cont_U : ContinuousOn R.U R.prices :=
  continuousOn_finsetSum _ fun i _ => (R.cont_u i).mono fun _ => R.price_mem i

theorem U_strict : StrictMonoOn R.U R.prices := by
  let _ := R.index_exists
  intro x hx y hy h
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    R.u_strict i (R.price_mem i hx) (R.price_mem i hy) h

theorem U_range {y : ℝ} (hy : y ∈ Icc (R.U (-R.Pmin)) (R.U R.Hmin)) :
    ∃ l ∈ R.prices, R.U l = y := intermediate_value_Icc R.price_lt.le R.cont_U hy

theorem U_lt : R.U (-R.Pmin) < R.U R.Hmin :=
  R.U_strict R.price_low R.price_high R.price_lt

theorem G_le {y : ℝ} {x : R.Vec} (hx : ∑ i, x i = y) :
    R.G y ≤ ∑ i, R.Gi i (x i) := by
  apply csInf_le _ (show _ ∈ {c | ∃ v : R.Vec, (∑ i, v i) = y ∧ c = ∑ i, R.Gi i (v i)}
    from ⟨x,hx,rfl⟩)
  use 0
  rintro z ⟨v, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => R.Gi_nonneg i _

/-- Vary just one store while keeping the total constraint exact. -/
theorem G_compare {y : ℝ} {x : R.Vec} (hx : R.Pooled y x) (i : Fin R.n) (z : ℝ) :
    R.G z - R.G y ≤ R.Gi i (x i + (z-y)) - R.Gi i (x i) := by
  let t := fun k => if k = i then z-y else 0
  have hs : ∑ k, (x k + t k) = z := by
    rw [Finset.sum_add_distrib, hx.1]
    simp [t]
  have e : ∀ k, R.Gi k (x k + t k) = R.Gi k (x k) +
      if k = i then R.Gi i (x i + (z-y)) - R.Gi i (x i) else 0 := by
    intro k
    by_cases h : k = i
    · subst k; simp [t]
    · simp [t,h]
  have h := R.G_le (x := fun k => x k + t k) hs
  simp only [e, Finset.sum_add_distrib, hx.2] at h
  simp at h
  linarith

theorem common_pool {y l : ℝ} {x : R.Vec} (hs : ∑ i, x i = y)
    (hd : ∀ i, deriv (R.Gi i) (x i) = l) :
    R.Pooled y x ∧ HasDerivAt R.G l y ∧ ∀ z, R.G y + l*(z-y) ≤ R.G z := by
  have cmp (v : R.Vec) :
      (∑ i, R.Gi i (x i)) + l * ((∑ i, v i)-y) ≤ ∑ i, R.Gi i (v i) := by
    rw [← hs, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := (R.diff_Gi i (x i)).hasDerivAt
    rw [hd i] at h
    exact support_line (R.convex_Gi i) h _
  have hp : R.Pooled y x := by
    refine ⟨hs, Eq.symm (IsLeast.csInf_eq (s :=
      {c | ∃ v : R.Vec, (∑ i, v i) = y ∧ c = ∑ i, R.Gi i (v i)}) ⟨⟨x,hs,rfl⟩,?_⟩)⟩
    rintro z ⟨v,hv,rfl⟩
    simpa [hv] using cmp v
  obtain ⟨i⟩ := R.index_exists
  have hl (z : ℝ) : R.G y + l * (z-y) ≤ R.G z := by
    apply le_csInf
    · exact ⟨_, fun k => if k = i then z else 0, by simp, rfl⟩
    rintro _ ⟨v,hv,rfl⟩
    simpa [hv, hp.2] using cmp v
  refine ⟨hp, ?_, hl⟩
  let g := fun z => R.Gi i (x i + (z-y))
  have hg : HasDerivAt g l y := by
    have h := (R.diff_Gi i (x i + (y-y))).hasDerivAt.comp y
      (((hasDerivAt_id' y).sub_const y).const_add (x i))
    simp only [sub_self, add_zero, hd, mul_one] at h
    exact h
  apply deriv_sandwich hg hl
  intro z
  simpa [g] using R.G_compare hp i z

theorem pooled_U {l : ℝ} (hl : l ∈ R.prices) :
    R.Pooled (R.U l) (fun i => R.u i l) :=
  (R.common_pool (x := fun i => R.u i l) rfl (fun i => R.deriv_at_u i hl)).1

theorem deriv_G_U {l : ℝ} (hl : l ∈ R.prices) : deriv R.G (R.U l) = l :=
  (R.common_pool (x := fun i => R.u i l) rfl (fun i => R.deriv_at_u i hl)).2.1.deriv

/-- Extend the allocation at an extreme price along the affine ray of
a store attaining the extreme penalty or holding charge. -/
theorem extreme_assignment (l y : ℝ) (i : Fin R.n) (hl : l ∈ R.prices)
    (hi : deriv (R.Gi i) (R.u i l + (y - R.U l)) = l) :
    ∃ x : R.Vec, (∑ k, x k) = y ∧ ∀ k, deriv (R.Gi k) (x k) = l := by
  refine ⟨fun k => R.u k l + if k = i then y - R.U l else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    simp [U]
  intro k
  by_cases h : k = i
  · subst k; simpa using hi
  · simpa [h] using R.deriv_at_u k hl

theorem common_low {y : ℝ} (hy : y ≤ R.U (-R.Pmin)) :
    ∃ x : R.Vec, (∑ k, x k) = y ∧ ∀ k, deriv (R.Gi k) (x k) = -R.Pmin := by
  obtain ⟨i,e,-⟩ := R.min_index R.P
  change R.Pmin = R.P i at e
  apply R.extreme_assignment _ _ i R.price_low
  rw [e, R.u_left, zero_add]
  rw [e] at hy
  exact R.deriv_Gi_low i (sub_nonpos.mpr hy)

theorem common_high {y : ℝ} (hy : R.U R.Hmin ≤ y) :
    ∃ x : R.Vec, (∑ k, x k) = y ∧ ∀ k, deriv (R.Gi k) (x k) = R.Hmin := by
  obtain ⟨i,e,-⟩ := R.min_index R.H
  change R.Hmin = R.H i at e
  apply R.extreme_assignment _ _ i R.price_high
  rw [e, R.u_right]
  rw [e] at hy
  exact R.deriv_Gi_high i (le_add_of_nonneg_right (sub_nonneg.mpr hy))

theorem pool_exists (y : ℝ) :
    ∃ l ∈ R.prices, ∃ x : R.Vec, (∑ i, x i) = y ∧ ∀ i, deriv (R.Gi i) (x i) = l := by
  rcases le_total y (R.U (-R.Pmin)) with h|h
  · exact ⟨_, R.price_low, R.common_low h⟩
  rcases le_total (R.U R.Hmin) y with h'|h'
  · exact ⟨_, R.price_high, R.common_high h'⟩
  obtain ⟨l, hl, rfl⟩ := R.U_range ⟨h,h'⟩
  exact ⟨l, hl, fun i => R.u i l, rfl, fun i => R.deriv_at_u i hl⟩

theorem pool_facts (y : ℝ) :
    (∃ x, R.Pooled y x) ∧ deriv R.G y ∈ R.prices ∧ DifferentiableAt ℝ R.G y ∧
    ∀ z, R.G y + deriv R.G y * (z-y) ≤ R.G z := by
  obtain ⟨l, hl, x, hs, hd⟩ := R.pool_exists y
  obtain ⟨hp, hD, he⟩ := R.common_pool hs hd
  rw [hD.deriv]
  exact ⟨⟨x,hp⟩, hl, hD.differentiableAt, he⟩

theorem G_nonneg (y : ℝ) : 0 ≤ R.G y := by
  obtain ⟨x,hx⟩ := (R.pool_facts y).1
  rw [← hx.2]
  exact Finset.sum_nonneg fun i _ => R.Gi_nonneg i _

theorem deriv_G_mem (y : ℝ) : deriv R.G y ∈ R.prices := (R.pool_facts y).2.1

theorem diff_G : Differentiable ℝ R.G := fun y => (R.pool_facts y).2.2.1

@[fun_prop] theorem cont_G : Continuous R.G := R.diff_G.continuous

theorem G_support (y z : ℝ) : R.G y + deriv R.G y * (z-y) ≤ R.G z := (R.pool_facts y).2.2.2 z

theorem deriv_G_mono : Monotone (deriv R.G) := by
  intro x y h
  rcases h.eq_or_lt with rfl | h'
  · exact le_rfl
  exact le_of_mul_le_mul_right
    (by linarith [R.G_support x y, R.G_support y x] :
      deriv R.G x * (y-x) ≤ deriv R.G y * (y-x)) (sub_pos.mpr h')

theorem convex_G : ConvexOn ℝ univ R.G :=
  Monotone.convexOn_univ_of_deriv R.diff_G R.deriv_G_mono

end OWMR.Retail
