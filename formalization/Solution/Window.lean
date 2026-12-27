module

public import Solution.Feller

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped BoundedContinuousFunction

variable (R : Retail) {L : ℕ+} {Q : Measure (R.Process L)}

theorem marginal_state_bound [IsProbabilityMeasure Q] (f : R.State L →ᵇ ℝ) (t : ℕ) :
    ‖∫ s, f s ∂(R.marginal Q t).fst‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := (R.marginal Q t).fst)
    (f := fun s => f s) (C := ‖f‖) (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

theorem occ_change (hf : R.FreeLaw Q) (H : ℕ) (f : R.State L →ᵇ ℝ) :
    |∫ q, R.changeTest f q ∂R.occupation H Q| ≤ 2 * ‖f‖ / (retained L H : ℝ) := by
  have := hf.1.1
  let g := fun t => ∫ s, f s ∂(R.marginal Q (t+1)).fst
  have he (j) : (∫ q, R.changeTest f q ∂R.marginal Q (j+1)) = g (j+1) - g j := by
    rw [R.change_mean,R.next_law hf]
  rw [R.occ_integral Q H _ (fun j => (R.changeTest f).integrable _)]
  simp_rw [he]
  rw [Finset.sum_range_sub,abs_div,abs_of_nonneg (Nat.cast_nonneg (retained L H) (α := ℝ)),
    two_mul]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (R.marginal_state_bound f _) (R.marginal_state_bound f _))) (Nat.cast_nonneg _)

theorem windowBound_proof : R.windowBoundGoal := by
  intro L h hh
  refine ⟨R.closed_reduced_graph L,
    ((R.closed_physical L).preimage continuous_fst).inter (R.closed_capped L),
    R.cont_cost h,3 * R.windowConst L h,mul_pos (by norm_num) (R.windowConst_pos L hh),
    fun Q hQ H hH => ?_⟩
  have := hQ.1.1.1
  exact ⟨R.occ_prob Q hH, R.occ_moment hh hQ.1 hH, R.occ_cost_le h Q hH, fun f =>
    ⟨R.cont_transition f,R.occ_change hQ.1 H f⟩⟩

end OWMR.Retail
