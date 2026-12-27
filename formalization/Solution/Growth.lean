module

public import Solution.FitAfter
public import Obligations.Value

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h b : ℝ}

theorem min_slope (i : Fin R.n) (x : ℝ) : -R.P i ≤ deriv (R.Gi i) x := by
  rcases le_total x 0 with hx|hx
  · exact (R.deriv_Gi_low i hx).ge
  · exact (R.deriv_Gi_low i le_rfl).ge.trans (R.deriv_Gi_mono i hx)

theorem max_slope (i : Fin R.n) (x : ℝ) : deriv (R.Gi i) x ≤ R.H i := by
  rcases le_total (R.endpoint i) x with hx|hx
  · exact (R.deriv_Gi_high i hx).le
  · exact (R.deriv_Gi_mono i hx).trans_eq (R.deriv_Gi_high i le_rfl)

theorem phi_inc_bound (i : Fin R.n) (h x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    R.phi h i (x+y) ≤ R.phi h i x + (R.P i + h) * y := by
  linarith [support_line (R.convex_phi i h) (R.hasDerivAt_phi i h (x+y)) x,
    mul_le_mul_of_nonneg_right (R.min_slope i (R.u i h - (x+y))) hy]

theorem phi_upper (i : Fin R.n) (h : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    R.phi h i x ≤ (R.P i + h) * x := by
  simpa using R.phi_inc_bound i h 0 hx

theorem Gi_linear (i : Fin R.n) (x : ℝ) : R.P i * (-x) ≤ R.Gi i x := by
  have hd := (R.diff_Gi i 0).hasDerivAt
  rw [R.deriv_Gi_low i le_rfl] at hd
  linarith [support_line (R.convex_Gi i) hd x,R.Gi_nonneg i 0]

theorem Gi_lower (i : Fin R.n) (x : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hmin : γ ≤ R.Pmin) :
    γ * (-x) ≤ R.Gi i x := by
  rcases le_total 0 x with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos hγ (neg_nonpos.mpr hx)).trans (R.Gi_nonneg i x)
  · exact (mul_le_mul_of_nonneg_right (hmin.trans (R.Pmin_le i)) (neg_nonneg.mpr hx)).trans
      (R.Gi_linear i x)

theorem growth_lower (hh : h ∈ R.rates) {v : R.Vec} (hb : b ≤ ∑ i, v i) :
    let γ := min h R.Pmin
    γ * (((∑ i, v i) - b) + ∑ i, v i) ≤ R.allocationCost h b v + γ * R.U h := by
  let γ := min h R.Pmin
  have hp : 0 ≤ γ := le_min hh.1.le R.Pmin_pos.le
  have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    R.Gi_lower i (R.u i h - v i) hp (min_le_right _ _)
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, R.sum_positions] at hx
  rw [R.allocation_identity]
  change γ * _ ≤ _ + γ * _
  linarith [mul_le_mul_of_nonneg_right (show γ ≤ h from min_le_left _ _) (sub_nonneg.mpr hb)]

theorem growth_proof : R.growthGoal := by
  intro L h hh s _ a ha
  have hp := lt_min hh.1 R.Pmin_pos
  refine ⟨hp,R.cost_nonneg hh ha.1.1,mul_le_mul_of_nonneg_left ?_ hp.le,
    R.growth_lower hh ha.1.1.1,?_⟩
  · exact abs_le.mpr ⟨by linarith [R.sum_nonneg ha.2],by linarith [ha.1.1.1]⟩
  · unfold cost allocationCost
    rw [sub_eq_add_neg,← mul_neg]
    exact add_le_add (add_le_add_right (Finset.sum_le_sum fun i _ =>
      R.phi_upper i h (ha.2 i)) _) (mul_le_mul_of_nonneg_left (neg_le_abs _) hh.1.le)

end OWMR.Retail
