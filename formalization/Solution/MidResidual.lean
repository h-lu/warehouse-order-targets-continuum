module

public import Solution.Truncate

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

theorem mid_quantity (R : Retail) (u : R.Joint L) (j : ℕ) :
    R.quantity (R.midPair u j) = (R.quantity (u j).1.1 + R.quantity (u j).1.2)/2 := by
  simp [quantity,order,back,midPair]; ring

theorem mid_split (R : Retail) (u : R.Joint L) (j : ℕ) (i : Fin R.n) :
    (R.midPair u j).2.1 i = ((u j).1.1.2.1 i + (u j).1.2.2.1 i)/2 := by
  simp [midPair]; ring

theorem mid_front (R : Retail) (u : R.Joint L) (j : ℕ) :
    R.front (R.midPair u j).1 = (R.front (u j).1.1.1 + R.front (u j).1.2.1)/2 := by
  simp [front,midPair]; ring

theorem mid_residual (R : Retail) (u : R.Joint L) (j : ℕ) :
    R.residual (R.midPair u j) = (R.residual (u j).1.1 + R.residual (u j).1.2)/2 := by
  simp only [residual,R.mid_split,R.mid_front,← Finset.sum_div,Finset.sum_add_distrib]
  ring

def splitError (R : Retail) {L : ℕ+} (u : R.Joint L) (j : ℕ) : R.Vec :=
  (u j).1.1.2.1 - (u j).1.2.2.1

namespace JointRun
variable (H : R.JointRun u)
include H

theorem defer_le (hγ : 0 < γ) (hh : γ ≤ κ/2) (t : ℕ) :
    γ * R.discrepancy κ u t ≤ R.quantity (R.midPair u t) := by
  by_cases h : κ ≤ max (R.quantity (u t).1.1) (R.quantity (u t).1.2)
  · have hl := (mul_le_of_le_one_right hγ.le (R.discrepancy_mem κ u t).2).trans hh
    rw [R.mid_quantity]
    rcases le_max_iff.mp h with he|he
    · exact hl.trans (div_le_div_of_nonneg_right
        (he.trans (le_add_of_nonneg_right (H.right.q_nonneg t))) (by norm_num))
    · exact hl.trans (div_le_div_of_nonneg_right
        (he.trans (le_add_of_nonneg_left (H.left.q_nonneg t))) (by norm_num))
  · simpa [discrepancy,h] using H.mid.q_nonneg t

theorem front_difference (t : ℕ) :
    R.front (u (t+(L:ℕ))).1.1.1 - R.front (u (t+(L:ℕ))).1.2.1 =
      (u t).1.1.2.2 - (u t).1.2.2.2 := by
  have h₁ := R.front_shift (u := fun j => (u j).1.1) (D := fun j => (u j).2) H.left.step t
  have h₂ := R.front_shift (u := fun j => (u j).1.2) (D := fun j => (u j).2) H.right.step t
  rw [h₁,h₂,add_sub_add_right_eq_sub]

theorem residual_diff (t : ℕ) :
    let k := t+(L:ℕ)
    |(∑ i, R.splitError u k i) - ((u t).1.1.2.2 - (u t).1.2.2.2)| ≤
      2 * R.residual (R.midPair u k) := by
  dsimp only
  rw [← H.front_difference,R.mid_residual]
  have h₁ := H.left.res_nonneg (t+(L:ℕ))
  have h₂ := H.right.res_nonneg (t+(L:ℕ))
  simp only [residual,splitError,Pi.sub_apply,Finset.sum_sub_distrib] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

theorem residual_or_split (κ : ℝ) (t : ℕ) :
    let k := t+(L:ℕ)
    R.discrepancy κ u t/4 ≤ R.residual (R.midPair u k) ∨
    R.discrepancy κ u t ≤ 4 * (R.n:ℝ) * ∑ i, trunc (R.splitError u k i)^2 := by
  intro k
  let p := (u t).1.1.2.2 - (u t).1.2.2.2
  have hd := (R.discrepancy_bounds κ u t).2
  rcases le_total (|p|/2) |∑ i, R.splitError u k i| with hl|hl
  · exact .inr (hd.trans (trunc_split hl))
  have hp := abs_sub_abs_le_abs_sub p (∑ i, R.splitError u k i)
  have hx : |p| - |∑ i, R.splitError u k i| ≤ 2 * R.residual (R.midPair u k) :=
    hp.trans (by rw [abs_sub_comm]; exact H.residual_diff t)
  left
  linarith [show R.discrepancy κ u t ≤ |p| from hd.trans ((trunc_sq _).trans (trunc_abs _))]

end JointRun
end OWMR.Retail
