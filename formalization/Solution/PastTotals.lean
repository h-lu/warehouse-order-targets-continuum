module

public import Solution.Offset

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {n : ℕ} {L : ℕ+} {j k : ℕ} {x y d : ℝ} {w : Fin n → ℝ}

def totalFrom (w : Fin n → ℝ) (j : ℕ) : ℝ := ∑ k, if j ≤ k.val then w k else 0

theorem totalFrom_zero (w : Fin n → ℝ) : totalFrom w 0 = ∑ k, w k := by simp [totalFrom]

theorem totalFrom_end (w : Fin n → ℝ) (hj : n ≤ j) : totalFrom w j = 0 :=
  Finset.sum_eq_zero (fun i _ => ite_eq_right (by omega))

theorem totalFrom_nonneg (hw : ∀ k, 0 ≤ w k) (j : ℕ) : 0 ≤ totalFrom w j :=
  Finset.sum_nonneg (fun i _ => by split; exact hw i; exact le_rfl)

theorem totalFrom_anti (hw : ∀ k, 0 ≤ w k) (hj : j ≤ k) : totalFrom w k ≤ totalFrom w j := by
  apply Finset.sum_le_sum
  intro i _
  split
  next hi => rw [ite_eq_left (hj.trans hi)]
  next => split; exact hw i; exact le_rfl

theorem totalFrom_high (n j : ℕ) (x : ℝ) :
    totalFrom (fun _ : Fin n => x) j = ((n-j : ℕ):ℝ) * x := by
  rcases le_or_gt n j with hj | hj
  · rw [totalFrom_end _ hj,Nat.sub_eq_zero_of_le hj,Nat.cast_zero,zero_mul]
  · have he : Finset.univ.filter (fun k : Fin n => j ≤ k.val) = Finset.Ici ⟨j,hj⟩ := by
      ext i
      exact by simp [Fin.le_def]
    rw [totalFrom,← Finset.sum_filter,he,Finset.sum_const,Fin.card_Ici,nsmul_eq_mul]

theorem totalFrom_le (hw : ∀ k, w k ≤ x) (j : ℕ) : totalFrom w j ≤ ((n-j : ℕ):ℝ) * x := by
  rw [← totalFrom_high]
  apply Finset.sum_le_sum
  intro i _
  split <;> simp only [*,le_refl]

def renew (w : Fin n → ℝ) (x : ℝ) : Fin n → ℝ :=
  fun i => if h : i.val+1 < n then w ⟨i.val+1,h⟩ else x

theorem renew_last (w : Fin n → ℝ) (x : ℝ) (hn : 0 < n) :
    renew w x ⟨n-1,by omega⟩ = x := by
  rw [renew,dite_eq_right (by dsimp; omega)]

theorem totalFrom_renew (w : Fin n → ℝ) (x : ℝ) (hj : j < n) :
    totalFrom (renew w x) j = totalFrom w (j+1) + x := by
  cases n with
  | zero => omega
  | succ n =>
    unfold totalFrom
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (n := n) (fun k =>
      if j+1 ≤ k.val then w k else 0)]
    simp [renew,show j ≤ n by omega]
    rfl

theorem past_renew (R : Retail) {w : Tail L} (hw : w ∈ R.past L) (hd : x ∈ Icc 0 R.total) :
    renew w x ∈ R.past L := by
  intro i
  unfold renew
  split
  · exact hw _
  · exact hd

theorem fromPast_eq (a : ℝ) (w : Tail L) (i : Fin ((L:ℕ)-1)) :
    fromPast a w i = a + totalFrom w i.val := rfl

end OWMR.Retail
