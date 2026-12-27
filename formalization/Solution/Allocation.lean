module

public import Solution.Cutoff

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

/-- The cost when the sum of the signed deficits need not bind. -/
theorem allocation_identity (h b : ℝ) (v : R.Vec) :
    R.allocationCost h b v =
      (∑ i, R.Gi i (R.u i h - v i)) + h * ((∑ i, v i)-b) := by
  unfold allocationCost refCost phi
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem sum_positions (h : ℝ) (v : R.Vec) :
    ∑ i, (R.u i h - v i) = R.U h - ∑ i, v i := Finset.sum_sub_distrib _ _

theorem G_allocation_le (h b : ℝ) (v : R.Vec) :
    R.G (R.U h - ∑ i, v i) + h * ((∑ i, v i)-b) ≤ R.allocationCost h b v := by
  rw [R.allocation_identity]
  exact add_le_add_left (R.G_le (R.sum_positions h v)) _

theorem allocation_nonneg {h b : ℝ} (hh : h ∈ R.rates)
    {v : R.Vec} (hv : b ≤ ∑ i, v i) : 0 ≤ R.allocationCost h b v :=
  (add_nonneg (R.G_nonneg _) (mul_nonneg hh.1.le (sub_nonneg.mpr hv))).trans
    (R.G_allocation_le _ _ _)

theorem ref_eq {h : ℝ} (hh : h ∈ R.rates) : R.refCost h = R.G (R.U h) :=
  (R.pooled_U (R.price_of_rate hh)).2

/-- Choose a fixed store to absorb any extension below the minimum-price total. -/
def lowStore : Fin R.n := Classical.choose (R.min_index R.P)

theorem lowStore_spec : R.Pmin = R.P R.lowStore :=
  (Classical.choose_spec (R.min_index R.P)).1

def assignment (y : ℝ) (i : Fin R.n) : ℝ :=
  R.u i (deriv R.G y) + if i = R.lowStore then min (y - R.U (-R.Pmin)) 0 else 0

@[fun_prop] theorem cont_assignment : Continuous R.assignment := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun y => R.u i (deriv R.G y)) :=
    (R.cont_u i).comp_continuous R.cont_deriv_G (fun y => R.price_mem i (R.deriv_G_mem y))
  unfold assignment
  by_cases he : i = R.lowStore
  · simp only [ite_eq_left he]; exact hc.add (by fun_prop)
  · simp only [ite_eq_right he,add_zero]; exact hc

theorem assignment_eq {y : ℝ} (hy : R.U (-R.Pmin) ≤ y) (i : Fin R.n) :
    R.assignment y i = R.u i (deriv R.G y) := by
  simp [assignment, min_eq_right (sub_nonneg.mpr hy)]

theorem assignment_pool {y : ℝ} (hy : y ≤ R.U R.Hmin) : R.Pooled y (R.assignment y) := by
  rcases le_total (R.U (-R.Pmin)) y with h|h
  · have he : R.assignment y = fun i => R.u i (deriv R.G y) := funext (R.assignment_eq h)
    rw [he]
    have hp := R.pooled_U (R.deriv_G_mem y)
    rwa [R.U_deriv_G_middle ⟨h,hy⟩] at hp
  have hs : ∑ i, R.assignment y i = y := by
    unfold assignment
    rw [R.deriv_G_low h, Finset.sum_add_distrib]
    simp only [min_eq_left (sub_nonpos.mpr h)]
    simp [U]
  refine (R.common_pool hs (l := -R.Pmin) ?_).1
  intro i
  unfold assignment
  rw [R.deriv_G_low h]
  by_cases hi : i = R.lowStore
  · subst i
    rw [ite_eq_left rfl, min_eq_left (sub_nonpos.mpr h), R.lowStore_spec, R.u_left, zero_add]
    rw [R.lowStore_spec] at h
    exact R.deriv_Gi_low _ (sub_nonpos.mpr h)
  · rw [ite_eq_right hi, add_zero, R.deriv_at_u i R.price_low]

theorem assignment_le {h y : ℝ} (hh : h ∈ R.rates) (hy : y ≤ R.U h) (i : Fin R.n) :
    R.assignment y i ≤ R.u i h := by
  have hp := R.price_of_rate hh
  have he := (R.deriv_G_mono hy).trans (R.deriv_G_U hp).le
  exact (add_le_of_nonpos_right (by split; exact min_le_right _ _; exact le_rfl)).trans
    ((R.u_strict i).monotoneOn (R.price_mem i (R.deriv_G_mem _)) (R.price_mem i hp) he)

def greedy (h b : ℝ) : R.Vec := fun i => R.u i h - R.assignment (R.U h - max b 0) i

@[fun_prop] theorem cont_greedy (h : ℝ) : Continuous (R.greedy h) := by
  unfold greedy
  fun_prop

theorem greedy_nonneg {h : ℝ} (hh : h ∈ R.rates) (b : ℝ) : 0 ≤ R.greedy h b :=
  fun i => sub_nonneg.mpr (R.assignment_le hh (sub_le_self _ (le_max_right b 0)) i)

theorem greedy_pooled {h : ℝ} (hh : h ∈ R.rates) (b : ℝ) :
    R.Pooled (R.U h - max b 0) (fun i => R.u i h - R.greedy h b i) := by
  simp only [greedy, sub_sub_cancel]
  exact R.assignment_pool ((sub_le_self _ (le_max_right _ _)).trans
    (R.U_strict.monotoneOn (R.price_of_rate hh) R.price_high hh.2))

theorem greedy_sum {h : ℝ} (hh : h ∈ R.rates) (b : ℝ) :
    ∑ i, R.greedy h b i = max b 0 := by
  have hs := (R.greedy_pooled hh b).1
  rw [R.sum_positions] at hs
  exact sub_right_injective hs

theorem greedy_cost {h : ℝ} (hh : h ∈ R.rates) (b : ℝ) :
    R.allocationCost h b (R.greedy h b) =
      R.G (R.U h - max b 0) + h * max (-b) 0 := by
  rw [R.allocation_identity, R.greedy_sum hh, (R.greedy_pooled hh b).2]
  congr 2
  rcases le_total 0 b with hb|hb
  · simp [hb]
  · simp [hb]

theorem m_formula {h : ℝ} (hh : h ∈ R.rates) (b : ℝ) :
    R.m h b = R.G (R.U h - max b 0) + h * max (-b) 0 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨R.greedy h b, (le_max_left _ _).trans_eq (R.greedy_sum hh b).symm,
    (R.greedy_cost hh b).symm⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  apply le_trans _ (R.G_allocation_le h b v)
  rcases le_total 0 b with hb|hb
  · rw [max_eq_left hb, max_eq_right (neg_nonpos.mpr hb), mul_zero, add_zero]
    have hd := (R.deriv_G_mono (sub_le_self (R.U h) hb)).trans
      (R.deriv_G_U (R.price_of_rate hh)).le
    linarith [R.G_support (R.U h - b) (R.U h - ∑ i, v i),
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hv)]
  · rw [max_eq_right hb, max_eq_left (neg_nonneg.mpr hb), sub_zero]
    have hd := R.G_support (R.U h) (R.U h - ∑ i, v i)
    rw [R.deriv_G_U (R.price_of_rate hh)] at hd
    linarith

theorem m_le {h b : ℝ} (hh : h ∈ R.rates) {v : R.Vec} (hv : b ≤ ∑ i, v i) :
    R.m h b ≤ R.allocationCost h b v := by
  apply csInf_le (s := {c | ∃ v : R.Vec, b ≤ ∑ i, v i ∧ c = R.allocationCost h b v})
    _ ⟨v,hv,rfl⟩
  use 0
  rintro _ ⟨u,hu,rfl⟩
  exact R.allocation_nonneg hh hu

theorem greedy_split {h : ℝ} (hh : h ∈ R.rates) (b : ℝ) :
    R.Split h b (R.greedy h b) :=
  ⟨R.greedy_nonneg hh b, (le_max_left _ _).trans_eq (R.greedy_sum hh b).symm,
    (R.greedy_cost hh b).trans (R.m_formula hh b).symm⟩

theorem m_nonneg {h : ℝ} (hh : h ∈ R.rates) (b : ℝ) : 0 ≤ R.m h b := by
  rw [R.m_formula hh]
  exact add_nonneg (R.G_nonneg _) (mul_nonneg hh.1.le (le_max_right _ _))

end OWMR.Retail
