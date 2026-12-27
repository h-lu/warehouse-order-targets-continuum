module

public import Solution.Distance

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h κ : ℝ} {C : R.Control L} {W : R.WordData C}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {t k j : ℕ} {P : Finset ℝ}
  {μ ν : Measure (R.Pair L)}

def coordGap (R : Retail) {L : ℕ+} (u : R.Joint L) (t : ℕ) :=
  (u t).1.1.2.2 - (u t).1.2.2.2

theorem JointRun.gap_next (H : R.JointRun u) (t : ℕ) :
    R.coordGap u (t+1) = R.coordGap u t + R.quantity (u (t+1)).1.2 -
      R.quantity (u (t+1)).1.1 := by
  have h₁ : R.back (u (t+1)).1.1.1 = (u t).1.1.2.2 + ∑ i, (u t).2 i :=
    (congrArg R.back (H.left.step t)).trans (R.next_back _ _ _)
  have h₂ : R.back (u (t+1)).1.2.1 = (u t).1.2.2.2 + ∑ i, (u t).2 i :=
    (congrArg R.back (H.right.step t)).trans (R.next_back _ _ _)
  unfold coordGap quantity order
  rw [h₁,h₂]
  ring

theorem disc_eq (ht : κ ≤ max (R.quantity (u t).1.1) (R.quantity (u t).1.2)) :
    R.discrepancy κ u t = trunc (R.coordGap u t)^2 := ite_eq_left ht

theorem close_gap (hp : 0 < κ) (ht : κ ≤ max (R.quantity (u t).1.1) (R.quantity (u t).1.2))
    (he : R.discrepancy κ u t < (min 1 κ)^2) : |R.coordGap u t| < κ := by
  rw [disc_eq ht] at he
  by_contra! hf
  exact he.not_ge (pow_le_pow_left₀ (le_min zero_le_one hp.le) (min_le_min le_rfl hf) 2)

theorem JointRun.no_skip (H : R.JointRun u) (hp : 0 < κ)
    (h₀ : κ ≤ R.quantity (u t).1.1)
    (h₁ : 4*((k:ℝ)+1)*κ ≤ R.quantity (u (t+k+1)).1.1)
    (he : ∀ j ≤ k+1, R.discrepancy κ u (t+j) < (min 1 κ)^2) :
    0 < R.quantity (u (t+k+1)).1.2 := by
  have hz (j) (hj : j ≤ k) : R.coordGap u (t+j) < ((j:ℝ)+1)*κ := by
    induction j with
    | zero =>
      have hu := close_gap hp (h₀.trans (le_max_left _ _)) (he 0 (by omega))
      simpa using (abs_lt.mp hu).2
    | succ j ih =>
      rw [← Nat.add_assoc]
      by_cases ht : κ ≤ max (R.quantity (u (t+j+1)).1.1) (R.quantity (u (t+j+1)).1.2)
      · have hu := he (j+1) (by omega)
        rw [← Nat.add_assoc] at hu
        exact (abs_lt.mp (close_gap hp ht hu)).2.trans_le
          (le_mul_of_one_le_left hp.le (by simp; positivity))
      · have hu := (le_max_right _ _).trans_lt (lt_of_not_ge ht)
        rw [H.gap_next,Nat.cast_succ]
        linarith [ih (by omega),show 0 ≤ R.quantity (u (t+j+1)).1.1 from H.left.q_nonneg _]
  have h₂ := he (k+1) le_rfl
  rw [← Nat.add_assoc] at h₂
  have h₃ : ((k:ℝ)+1)*κ ≥ κ := le_mul_of_one_le_left hp.le (by simp)
  have h₄ : κ ≤ R.quantity (u (t+k+1)).1.1 := by linarith
  have h₅ := (abs_lt.mp (close_gap hp (h₄.trans (le_max_left _ _)) h₂)).1
  rw [H.gap_next] at h₅
  linarith [hz k le_rfl]

end OWMR.Retail
