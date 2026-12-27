module

public import Solution.OccupationSum

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem three_sums {n L H : ℕ} (hn : n+1+L ≤ H) (f : ℕ → ℝ≥0∞) :
    ∑ t ∈ Finset.range n, (1 + f t + f (t+1) + f (t+1+L)) ≤
      3 * (H + ∑ t ∈ Finset.range H, f t) := by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one]
  have h₁ : (n:ℝ≥0∞) ≤ H := Nat.cast_le.mpr (by omega)
  have h₂ := shifted_sum_le (j := 0) (n := n) (H := H) (by omega) f
  have h₃ := shifted_sum_le (j := 1) (n := n) (H := H) (by omega) f
  have h₄ := shifted_sum_le (j := 1+L) (n := n) (H := H) (by omega) f
  simp only [Nat.add_zero,← Nat.add_assoc] at h₂ h₄
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans ?_
  let y := ∑ t ∈ Finset.range H, f t
  calc
    (H:ℝ≥0∞) + y + y + y ≤ (H+y) + (H+y) + (H+y) :=
      add_le_add (add_le_add le_rfl le_add_self) le_add_self
    _ = _ := by ring

variable (R : Retail) {L : ℕ+} {Q : Measure (R.Process L)} {h : ℝ} {H : ℕ}

theorem occ_moment (hh : h ∈ R.rates) (hf : R.FreeLaw Q) (hn : 0 < retained L H) :
    (∫⁻ q, ENNReal.ofReal ‖q‖ ∂R.occupation H Q) ≤ ENNReal.ofReal (3 * R.windowConst L h) *
      (((H : ℝ≥0∞) + R.processCost h Q H) / (retained L H : ℝ≥0∞)) := by
  have hl : retained L H + 1 + (L:ℕ) ≤ H := by unfold retained at *; omega
  rw [R.occ_lintegral,ENNReal.ofReal_mul (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]
  refine le_trans (ENNReal.div_le_div_right
    (Finset.sum_le_sum (s := Finset.range (retained L H)) fun t _ =>
      R.window_estimate hh hf t) _) ?_
  rw [← Finset.mul_sum]
  refine (ENNReal.div_le_div_right (mul_le_mul_right (three_sums hl
    (fun t => R.lawCost h (R.marginal Q t))) _) _).trans ?_
  unfold processCost
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

end OWMR.Retail
