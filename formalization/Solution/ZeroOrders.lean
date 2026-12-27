module

public import Solution.SpanBound

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {k : ℕ} {p : ℝ}

/-- At distance k from the first replacement receipt, the earlier coordinates coincide. -/
structure Replaced (p : ℝ) (k : ℕ) (s t : R.State L) : Prop where
  left : R.Reduced s
  right : R.Reduced t
  stores : s.1 = t.1
  last : 0 ≤ R.back t
  agree : ∀ i : Fin L, i.val < k → s.2 i = t.2 i
  index : k < (L:ℕ)
  original : p ≤ s.2 ⟨k,index⟩
  smaller : t.2 ⟨k,index⟩ ≤ ((L:ℕ)-(k:ℝ))*R.total

theorem start_zero (_hs : R.Reduced s) {a : R.Action} (ha : R.Allowed s a)
    (hp : 0 ≤ a.2) : R.Allowed s (a.1,0) :=
  ⟨⟨⟨ha.1.1.1,hp.trans ha.1.1.2⟩,ha.1.2⟩,ha.2⟩

theorem replaced_start (hs : R.Reduced s) {a : R.Action} (ha : R.Allowed s a)
    (hp : 0 ≤ a.2) {D : R.Vec} (hd : D ∈ R.box) :
    R.Replaced a.2 ((L:ℕ)-1) (R.nextState s a D) (R.nextState s (a.1,0) D) := by
  have hl := L.pos
  have he := R.sum_nonneg hd.1
  refine ⟨R.next_reduced hs ha hd,R.next_reduced hs (R.start_zero hs ha hp) hd,rfl,?_,?_,
    Nat.sub_lt hl Nat.zero_lt_one,?_,?_⟩
  · rw [R.next_back]; exact add_nonneg le_rfl he
  · intro i hi
    simp [nextState,show i.val + 1 < (L:ℕ) by omega]
  · rw [show (R.nextState s a D).2 ⟨_,_⟩ = a.2 + ∑ i, D i from R.next_back s a D]
    exact le_add_of_nonneg_right he
  · change R.back (R.nextState s (a.1,0) D) ≤ _
    rw [R.next_back,Nat.cast_sub hl,Nat.cast_one]
    simp only [zero_add,sub_sub_cancel,one_mul]
    exact R.sum_le_total hd

namespace Replaced
variable {R} {a : R.Action}

theorem front (hr : R.Replaced p (k+1) s t) : R.front s = R.front t :=
  hr.agree _ (Nat.zero_lt_succ _)

theorem allowed (hr : R.Replaced p (k+1) s t) (ha : R.Allowed s a) :
    R.Allowed t (a.1,0) :=
  ⟨⟨⟨hr.front.ge.trans ha.1.1.1,hr.last⟩,hr.stores ▸ ha.1.2⟩,ha.2⟩

theorem step (hr : R.Replaced p (k+1) s t) (ha : R.Allowed s a)
    {D : R.Vec} (hd : D ∈ R.box) :
    R.Replaced p k (R.nextState s a D) (R.nextState t (a.1,0) D) := by
  have hi := hr.index
  refine ⟨R.next_reduced hr.left ha hd,R.next_reduced hr.right (hr.allowed ha) hd,
    rfl,?_,?_,by omega,?_,?_⟩
  · rw [R.next_back]; exact add_nonneg le_rfl (R.sum_nonneg hd.1)
  · intro i hi'
    simp only [nextState,show i.val+1 < (L:ℕ) by omega,↓reduceDIte]
    rw [hr.agree _ (by simp; exact hi')]
  · simp only [nextState,hi,↓reduceDIte]
    exact hr.original.trans (le_add_of_nonneg_right (R.sum_nonneg hd.1))
  · simp only [nextState,hi,↓reduceDIte]
    have he := hr.smaller
    rw [Nat.cast_add,Nat.cast_one] at he
    linarith [R.sum_le_total hd]

theorem finish (hr : R.Replaced p 0 s t) :
    p ≤ R.front s ∧ ‖t.2‖ ≤ R.volumeCap L := by
  have hb : R.front t ≤ R.volumeCap L := by simpa [Retail.front,volumeCap] using hr.smaller
  exact ⟨hr.original,(pi_norm_le_iff_of_nonneg (R.volumeCap_pos _).le).mpr fun i =>
    (abs_of_nonneg (hr.last.trans (R.back_le_at hr.right.1 i))).le.trans
      ((R.front_le_at hr.right.1 i).trans hb)⟩

end Replaced
end OWMR.Retail
