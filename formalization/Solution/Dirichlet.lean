module

public import Solution.Beta

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

namespace Dirichlet

variable {I : Type} [Fintype I]

/-- Beta recursion with a positive exponent parameter for the residual coordinate. -/
def region (r : ℝ) : Set (I → ℝ) := {x | (∀ i, 0 < x i) ∧ (∑ i, x i) < r}

def kernel (c p : I → ℝ) (b r : ℝ) (x : I → ℝ) : ℝ≥0∞ :=
  (region r).indicator (fun y => ENNReal.ofReal
    ((r - ∑ i, y i) ^ (b-1) * ∏ i, c i * y i ^ (p i-1))) x

def factor (c p : I → ℝ) (b : ℝ) : ℝ :=
  Real.Gamma b * (∏ i, c i * Real.Gamma (p i)) / Real.Gamma ((∑ i, p i) + b)

theorem size_pos {p : I → ℝ} {b : ℝ} (hp : ∀ i, 0 < p i) (hb : 0 < b) :
    0 < (∑ i, p i) + b := add_pos_of_nonneg_of_pos
  (Finset.sum_nonneg fun i _ => (hp i).le) hb

theorem factor_pos {c p : I → ℝ} {b : ℝ} (hc : ∀ i, 0 < c i)
    (hp : ∀ i, 0 < p i) (hb : 0 < b) : 0 < factor c p b :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos hb)
    (Finset.prod_pos fun i _ => mul_pos (hc i) (Real.Gamma_pos_of_pos (hp i))))
    (Real.Gamma_pos_of_pos (size_pos hp hb))

theorem measurable_region (r : ℝ) : MeasurableSet (region (I := I) r) := by
  have h : MeasurableSet {x : I → ℝ | ∀ i, 0 < x i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  exact h.inter (measurableSet_lt (show Measurable (fun x : I → ℝ => ∑ i, x i) by fun_prop) (measurable_const (a := r)))

@[fun_prop] theorem measurable_kernel (c p : I → ℝ) (b r : ℝ) :
    Measurable (kernel c p b r) := by
  unfold kernel
  exact Measurable.indicator (by fun_prop) (measurable_region _)

theorem slice {n : ℕ} (c p : Fin (n+1) → ℝ) (hc : 0 < c 0) (b r t : ℝ)
    (x : Fin n → ℝ) :
    kernel c p b r (Fin.cons t x) =
      (Ioo 0 r).indicator (fun s => ENNReal.ofReal (c 0 * s ^ (p 0-1)) *
        kernel (fun i => c i.succ) (fun i => p i.succ) b (r-s) x) t := by
  have he : (Fin.cons t x : Fin (n+1) → ℝ) ∈ region r ↔
      t ∈ Ioo 0 r ∧ x ∈ region (r-t) := by
    simp only [region, mem_ofPred_eq, Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, mem_Ioo]
    refine ⟨fun h => ⟨⟨h.1.1, ?_⟩,h.1.2,by linarith [h.2]⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩, by linarith [h.2.2]⟩⟩
    exact lt_of_le_of_lt (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => (h.1.2 i).le)) h.2
  unfold kernel
  by_cases ht : t ∈ Ioo 0 r
  · rw [indicator_of_mem ht]
    by_cases hx : x ∈ region (r-t)
    · rw [indicator_of_mem hx, indicator_of_mem (he.mpr ⟨ht,hx⟩),
        ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg ht.1.le _))]
      simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, sub_add_eq_sub_sub]
      congr 1
      ring
    · rw [indicator_of_notMem hx, mul_zero, indicator_of_notMem (mt he.mp fun h => hx h.2)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt he.mp fun h => ht h.1)]

theorem beta_lintegral {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (∫⁻ x in Ioo 0 r, ENNReal.ofReal (x ^ (a-1) * (r-x) ^ (b-1))) =
      ENNReal.ofReal (r ^ (a+b-1) * Real.Gamma a * Real.Gamma b / Real.Gamma (a+b)) := by
  rw [← beta_real ha hb hr, ofReal_integral_eq_lintegral_ofReal (beta_slice_proof a b r ha hb hr).1]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

end Dirichlet
end OWMR.Retail
