module

public import Solution.Dirichlet

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

namespace Dirichlet

variable {n : ℕ} (c p : Fin (n+1) → ℝ) (b : ℝ)
  (hc : ∀ i, 0 < c i) (hp : ∀ i, 0 < p i) (hb : 0 < b)

theorem split_integral (r : ℝ) :
    (∫⁻ z, kernel c p b r z) =
      ∫⁻ t, ∫⁻ x : Fin n → ℝ, kernel c p b r (Fin.cons t x) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  rw [← he.lintegral_comp (measurable_kernel c p b r)]
  refine (lintegral_prod _ ((measurable_kernel c p b r).comp he.measurable).aemeasurable).trans ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

include hc hp hb in
theorem recurse (r : ℝ) (hr : 0 < r)
    (ih : ∀ s : ℝ, 0 < s →
      (∫⁻ x, kernel (fun i : Fin n => c i.succ) (fun i => p i.succ) b s x) =
        ENNReal.ofReal (s ^ ((∑ i : Fin n, p i.succ) + b - 1) *
          factor (fun i : Fin n => c i.succ) (fun i => p i.succ) b)) :
    (∫⁻ z, kernel c p b r z) = ENNReal.ofReal
      (r ^ ((∑ i, p i) + b - 1) * factor c p b) := by
  let a := (∑ i : Fin n, p i.succ) + b
  let C := factor (fun i : Fin n => c i.succ) (fun i => p i.succ) b
  have ha : 0 < a := size_pos (fun i => hp i.succ) hb
  have hC : 0 < C := factor_pos (fun i => hc i.succ) (fun i => hp i.succ) hb
  let f := fun t : ℝ => ENNReal.ofReal (t ^ (p 0-1) * (r-t) ^ (a-1))
  have hu (t : ℝ) : (∫⁻ x : Fin n → ℝ, kernel c p b r (Fin.cons t x)) =
      (Ioo 0 r).indicator (fun y => ENNReal.ofReal (c 0 * C) * f y) t := by
    by_cases ht : t ∈ Ioo 0 r
    · simp_rw [slice c p (hc 0), indicator_of_mem ht]
      rw [lintegral_const_mul _ (measurable_kernel _ _ _ _), ih _ (sub_pos.mpr ht.2)]
      unfold f
      rw [← ENNReal.ofReal_mul (mul_nonneg (hc 0).le (Real.rpow_nonneg ht.1.le _)),
        ← ENNReal.ofReal_mul (mul_pos (hc 0) hC).le]
      congr 1
      unfold C a
      ring
    · simp [slice c p (hc 0), ht]
  rw [split_integral]
  simp_rw [hu]
  rw [lintegral_indicator measurableSet_Ioo,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold f
  rw [beta_lintegral (hp 0) ha hr, ← ENNReal.ofReal_mul (mul_pos (hc 0) hC).le]
  congr 1
  rw [factor, Fin.sum_univ_succ, Fin.prod_univ_succ,
    add_assoc (p 0) _ b]
  change c 0 * C * _ = r ^ (p 0 + a - 1) * (_ / Real.Gamma (p 0 + a))
  have hne := (Real.Gamma_pos_of_pos ha).ne'
  unfold C factor
  unfold a at *
  field_simp

end Dirichlet
end OWMR.Retail
