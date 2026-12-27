module

public import Solution.Margins

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem shift_sum {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (p : ℝ) :
    (∑ i : Fin n, if hi : i.val+1 < n then v ⟨i.val+1,hi⟩ else p) =
      (∑ i, v i) - v ⟨0,hn⟩ + p := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ v]
    simp
    rfl

def pipeSum (R : Retail) {L : ℕ+} (s : R.State L) := ∑ i, s.2 i

theorem pipeSum_next (R : Retail) {L : ℕ+} (s : R.State L) (a : R.Action) (D : R.Vec) :
    R.pipeSum (R.nextState s a D) =
      R.pipeSum s - R.front s + a.2 + (L:ℕ) * ∑ i, D i := by
  simp only [pipeSum,nextState,Finset.sum_add_distrib,shift_sum L.pos,front,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

variable {R : Retail} {L : ℕ+} {s t : R.State L} {a : R.Action} {D : R.Vec}
  {n : ℕ}

/-- State t is the reference. The leading n slots of s still differ,
and each one permits zero unfilled demand even after maximal draws. -/
structure CopySlots (R : Retail) {L : ℕ+} (n : ℕ) (s t : R.State L) : Prop where
  len : n ≤ (L:ℕ)
  first : ∀ j : Fin L, j.val < n → s.2 j ≤ -(j.val:ℝ)*R.total
  rest : ∀ j : Fin L, n ≤ j.val → s.2 j = t.2 j

namespace CopySlots

theorem last (H : R.CopySlots n s t) (hn : n < (L:ℕ)) : R.back s = R.back t :=
  H.rest _ (show n ≤ (L:ℕ)-1 by omega)

theorem front (H : R.CopySlots (n+1) s t) : R.front s ≤ 0 := by
  simpa [Retail.front] using H.first ⟨0,L.pos⟩ (Nat.succ_pos _)

theorem move (H : R.CopySlots (n+1) s t) (a : R.Action) (hd : D ∈ R.box) :
    R.CopySlots n (R.nextState s a D) (R.nextState t a D) := by
  have hl := H.len
  refine ⟨by omega,fun j hj => ?_,fun j hj => ?_⟩
  · have hi : j.val+1 < (L:ℕ) := by omega
    simp only [nextState,dite_eq_left hi]
    have h := H.first ⟨j.val+1,hi⟩ (Nat.succ_lt_succ hj)
    simp only [Nat.cast_add,Nat.cast_one] at h
    linarith [R.sum_le_total hd]
  · simp only [nextState]
    split
    · congr 1
      exact H.rest _ (Nat.succ_le_succ hj)
    · rfl

end CopySlots

theorem copy_start (t : R.State L) (hs : R.Profile 0 s) : R.CopySlots L s t :=
  ⟨le_rfl,fun j _ => by simpa [neg_mul] using hs j,fun j hj => by omega⟩

end OWMR.Retail
