module

public import Solution.GridRemainder

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {B K : ℝ}

theorem GridRun.terminal_sq (G : R.GridRun h C J u v) (k : ℕ) :
    C.spacing J * R.terminalError u v (k+1) ≤
    R.totalError u v k ^ 2 + (1+((L:ℕ):ℝ))*C.spacing J ^ 2 := by
  have hs := G.ready.spacing_pos G.size
  have he : R.terminalError u v (k+1) ≤ R.totalError u v k + ((L:ℕ):ℝ)*C.spacing J := by
    rw [terminalError,Nat.cast_succ,add_sub_cancel_right]
    refine add_le_add (R.ships_sum_le u v k)
      ((Finset.sum_le_sum (g := fun _ => C.spacing J) fun j _ => ?_).trans_eq (by simp))
    rw [abs_of_nonneg (G.err_all _).1]
    exact (G.err_all _).2
  refine (mul_le_mul_of_nonneg_left he hs.le).trans ?_
  linarith [sq_nonneg (R.totalError u v k - C.spacing J),sq_nonneg (R.totalError u v k),
    sq_nonneg (C.spacing J)]

def MomentBound (R : Retail) {L : ℕ+} (u v : (ℕ → R.Vec) → R.Process L) (b : ℝ) : Prop :=
  ∀ k, Integrable (fun D => R.totalError (u D) (v D) k ^ 2) R.stream ∧
    (∫ D, R.totalError (u D) (v D) k ^ 2 ∂R.stream) ≤ b

namespace Ready
variable (H : R.Ready h C)
include H

theorem mean_terminal (hj : 2 ≤ J) (hs : s ∈ C.bandSet)
    (hb : R.MomentBound (C.trajectory s) (C.rounded J s) (B * C.spacing J ^ 2)) (k : ℕ)
    (hi : Integrable (fun D => R.terminalError (C.trajectory s D) (C.rounded J s D) (k+1)) R.stream) :
    (∫ D, R.terminalError (C.trajectory s D) (C.rounded J s D) (k+1) ∂R.stream) ≤
      (B + (1+((L:ℕ):ℝ)))*C.spacing J := by
  obtain ⟨h₁,h₂⟩ := hb k
  apply le_of_mul_le_mul_left _ (H.spacing_pos hj)
  have hu := integral_mono_ae (hi.const_mul (C.spacing J))
    (h₁.add (integrable_const ((1+((L:ℕ):ℝ))*C.spacing J^2)))
    (R.stream_ae.mono fun _ hd => (H.grid_run hj hs hd).terminal_sq k)
  simp only [Pi.add_apply,integral_const_mul] at hu
  rw [integral_add h₁ (integrable_const _),integral_const,probReal_univ,one_smul] at hu
  exact hu.trans ((add_le_add_left h₂ _).trans_eq (by ring))

theorem mean_linear (hj : 2 ≤ J) (hs : s ∈ C.bandSet) (hK : 0 ≤ K)
    (hb : R.MomentBound (C.trajectory s) (C.rounded J s) (B * C.spacing J ^ 2))
    (hl : ∀ n : ℕ, 1 ≤ n →
      let cost := fun D => R.linearTerm h (C.trajectory s D) (C.rounded J s D) n
      let err := fun D => R.terminalError (C.trajectory s D) (C.rounded J s D) n
      Integrable cost R.stream ∧ Integrable err R.stream ∧
        (∫ D, cost D ∂R.stream) ≤ K * (∫ D, err D ∂R.stream)) (n : ℕ) :
    Integrable (fun D => R.linearTerm h (C.trajectory s D) (C.rounded J s D) n) R.stream ∧
    (∫ D, R.linearTerm h (C.trajectory s D) (C.rounded J s D) n ∂R.stream) ≤
      (K * (B+(1+((L:ℕ):ℝ)))) * C.spacing J := by
  cases n with
  | zero =>
    have bp : 0 ≤ B := by
      have hn := (integral_nonneg (μ := R.stream) (fun D =>
        sq_nonneg (R.totalError (C.trajectory s D) (C.rounded J s D) 0))).trans (hb 0).2
      exact nonneg_of_mul_nonneg_left hn (sq_pos_of_pos (H.spacing_pos hj))
    have := H.spacing_pos hj
    simp only [linearTerm,Finset.range_zero,Finset.sum_empty,integral_zero]
    exact ⟨integrable_const _,by positivity⟩
  | succ k =>
    obtain ⟨hi,hi',he⟩ := hl (k+1) (Nat.succ_pos _)
    rw [mul_assoc]
    exact ⟨hi,he.trans (mul_le_mul_of_nonneg_left (H.mean_terminal hj hs hb k hi') hK)⟩

end Ready
end OWMR.Retail
