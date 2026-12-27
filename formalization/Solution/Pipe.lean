module

public import Solution.Receipt
public import Obligations.Dynamics

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {n : ℕ} {l : ℕ+}

/-- Amount in the first j pipeline slots. Indices beyond the pipe add nothing. -/
def heads (a : Fin n → ℝ) (j : ℕ) := ∑ k, if k.val < j then a k else 0

@[simp] theorem heads_zero (a : Fin n → ℝ) : heads a 0 = 0 := by simp [heads]

theorem heads_full (a : Fin n → ℝ) {j : ℕ} (hj : n ≤ j) : heads a j = ∑ k, a k :=
  Finset.sum_congr rfl fun i _ => ite_eq_left (i.isLt.trans_le hj)

theorem heads_mono {a : Fin n → ℝ} (ha : 0 ≤ a) : Monotone (heads a) := by
  intro j k hjk
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | exact ha i | omega

theorem heads_succ (a : Fin n → ℝ) (j : Fin n) :
    heads a (j.val + 1) = heads a j.val + a j := by
  have e : a j = ∑ i, if i = j then a i else 0 := by simp
  unfold heads
  conv_rhs => rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · simp [hi]
  · simp [hi, show (i.val < j.val + 1) ↔ i.val < j.val by omega]

theorem heads_advance (a : Pipe l) (q : ℝ) (j : ℕ) :
    due a q + heads (advance a q) j =
      heads a (j+1) + if (l : ℕ)-1 ≤ j then q else 0 := by
  let f := Fin.snoc (α := fun _ => ℝ) a q
  have h : heads f (j+1) = due a q + heads (advance a q) j := by
    rw [heads, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.succ_pos, ite_true, Fin.val_succ, Nat.succ_lt_succ_iff]
    rfl
  rw [← h, heads, Fin.sum_univ_castSucc]
  simp [f, heads]

theorem due_sum (a : Pipe l) (q : ℝ) :
    due a q + ∑ k, advance a q k = (∑ k, a k) + q := by
  have h := heads_advance a q ((l:ℕ)-1)
  rwa [heads_full _ le_rfl, heads_full _ (Nat.le_succ _), ite_eq_left le_rfl] at h

theorem due_nonneg {a : Pipe l} {q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    0 ≤ due a q ∧ 0 ≤ advance a q := by
  have h (j : Fin ((l:ℕ)-1+1)) : 0 ≤ Fin.snoc (α := fun _ => ℝ) a q j := by
    induction j using Fin.lastCases with
    | last => simpa using hq
    | cast i => simpa using ha i
  exact ⟨h 0, fun j => h j.succ⟩

theorem cumulative_due (a : ℕ → Pipe l) (q : ℕ → ℝ)
    (ha : ∀ t, a (t+1) = advance (a t) (q t)) (t m : ℕ) (hm : m ≤ l) :
    (∑ k ∈ Finset.range m, due (a (t+k)) (q (t+k))) =
      heads (a t) m + if (l:ℕ) ≤ m then q t else 0 := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have h : m < (l:ℕ) := hm
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, ← Nat.add_assoc, show ∀ k, t+k+1 = t+1+k from fun k => by omega]
    rw [ih _ h.le, ite_eq_right (not_le.mpr h), add_zero, ha, add_comm,
      heads_advance]
    simp only [show ((l:ℕ)-1 ≤ m) ↔ ((l:ℕ) ≤ m+1) by omega]

theorem due_delayed (a : ℕ → Pipe l) (q : ℕ → ℝ)
    (ha : ∀ t, a (t+1) = advance (a t) (q t)) (t : ℕ) :
    due (a (t+((l:ℕ)-1))) (q (t+((l:ℕ)-1))) = q t := by
  have e := cumulative_due a q ha t l le_rfl
  have e' := cumulative_due a q ha t ((l:ℕ)-1) (Nat.sub_le _ _)
  rw [heads_full _ (Nat.sub_le _ _), ite_eq_left le_rfl] at e
  rw [heads_full _ le_rfl, ite_eq_right (not_le.mpr (Nat.sub_lt l.pos zero_lt_one))] at e'
  conv_lhs at e => arg 1; rw [← Nat.sub_add_cancel l.pos]
  rw [Finset.sum_range_succ, e', add_zero] at e
  exact add_left_cancel e

end OWMR.Retail
