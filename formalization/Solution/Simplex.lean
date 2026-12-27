module

public import Solution.Rows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem centered_second_moment {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) {m : ℝ} (hm : (∫ x, f x ∂μ) = m) :
    Integrable (fun x => (f x - m)^2) μ ∧
      (∫ x, (f x - m)^2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - m ^ 2 := by
  have h (x) : (f x - m) ^ 2 = f x ^ 2 - 2*m * f x + m^2 := by ring
  simp_rw [h]
  have hi := hf.const_mul (2*m)
  refine ⟨(hs.sub hi).add (integrable_const _), ?_⟩
  erw [integral_add (hs.sub hi) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub hs hi, integral_const_mul, hm, integral_const, probReal_univ, one_smul]
  ring

variable (R : Retail) {c p : R.Vec}

theorem variance_row (hc : R.Powers c p) (i : Fin R.n) (L : ℕ) :
    let a := R.shape p L
    let m := R.d * (L : ℝ) * p i / a
    Integrable (fun x => (R.row i L x - m)^2) (R.normalized c p L) ∧
      (∫ x, (R.row i L x - m)^2 ∂R.normalized c p L) =
        R.d^2 * (L : ℝ) * p i * (a - (L : ℝ) * p i) / (a^2 * (a+1)) := by
  have := R.normalized_prob hc L
  obtain ⟨hi,he⟩ := centered_second_moment (R.integrable_row hc i L)
    (R.integrable_row_sq hc i L) (R.mean_row hc i L)
  refine ⟨hi, he.trans ?_⟩
  rw [R.mean_row_sq hc]
  have ha := R.shape_pos hc L
  have ha' := add_pos ha zero_lt_one
  field_simp
  ring

theorem simplex_proof : R.simplexGoal := by
  intro c p hc L _
  refine ⟨R.scale_pos hc L, R.weight_integrable hc L, R.weight_integral hc L,
    R.normalized_prob hc L, R.normalized_ae c p L, fun i => ?_, R.mean_squareSum hc L⟩
  exact ⟨R.integrable_row hc i L, (R.variance_row hc i L).1, R.mean_row hc i L,
    (R.variance_row hc i L).2⟩

end OWMR.Retail
