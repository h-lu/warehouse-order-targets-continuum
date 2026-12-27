module

public import Solution.Berge

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a : R.Action} {k : ℕ} {d : ℝ}

/-- The higher coordinate will still be nonpositive when it becomes the front. -/
structure Raised (s t : R.State L) (k : ℕ) (d : ℝ) : Prop where
  left : R.Reduced s
  right : R.Reduced t
  pos : 0 ≤ d
  index : k < (L:ℕ)
  store : t.1 = s.1
  pipe : ∀ i : Fin L, t.2 i = s.2 i + if i.val = k then d else 0
  cap : t.2 ⟨k,index⟩ ≤ -(k:ℝ) * R.total

namespace Raised
variable {R}
theorem front (H : R.Raised s t k d) :
    R.front t = R.front s + if k = 0 then d else 0 := by
  simpa only [Retail.front,eq_comm (a := (0:ℕ))] using H.pipe ⟨0,L.pos⟩

theorem allowed (H : R.Raised s t k d) (ha : R.Allowed s a) : R.Allowed t a := by
  refine ⟨⟨⟨?_,ha.1.1.2.trans ?_⟩,H.store.symm ▸ ha.1.2⟩,ha.2⟩
  · by_cases hk : k = 0
    · subst k
      exact (show R.front t ≤ 0 by simpa [Retail.front] using H.cap).trans (R.sum_nonneg ha.2)
    · simpa [H.front,hk] using ha.1.1.1
  · unfold back
    rw [H.pipe]
    exact le_add_of_nonneg_right (by split; exacts [H.pos,le_rfl])

theorem same (H : R.Raised s t 0 d) (a : R.Action) (D : R.Vec) :
    R.nextState t a D = R.nextState s a D := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [nextState]
  split <;> simp [H.pipe]

theorem step (H : R.Raised s t (k+1) d) (ha : R.Allowed s a)
    {D : R.Vec} (hD : D ∈ R.box) :
    R.Raised (R.nextState s a D) (R.nextState t a D) k d := by
  have hi := H.index
  refine ⟨R.next_reduced H.left ha hD,R.next_reduced H.right (H.allowed ha) hD,
    H.pos,by omega,rfl,fun i => ?_,?_⟩
  · simp only [nextState]
    by_cases hj : i.val+1 < (L:ℕ)
    · simp only [hj,↓reduceDIte,H.pipe,Nat.add_right_cancel_iff]; ring
    · simp [hj,show i.val ≠ k by omega]
  · simp only [nextState,hi,↓reduceDIte]
    have hu := H.cap
    rw [Nat.cast_add,Nat.cast_one] at hu
    linarith [R.sum_le_total hD]

end Raised

theorem raised_order (hs : R.Reduced s) (ha : R.Allowed s a)
    (hp : a.2 < R.floorP s) {D : R.Vec} (hD : D ∈ R.box) :
    R.Raised (R.nextState s a D) (R.nextState s (a.1,R.floorP s) D)
      ((L:ℕ)-1) (R.floorP s - a.2) := by
  have hl := L.pos
  have he : R.Allowed s (a.1,R.floorP s) :=
    ⟨⟨⟨ha.1.1.1,min_le_left _ _⟩,ha.1.2⟩,ha.2⟩
  refine ⟨R.next_reduced hs ha hD,R.next_reduced hs he hD,
    (sub_pos.mpr hp).le,by omega,rfl,fun i => ?_,?_⟩
  · by_cases hj : i.val+1 < (L:ℕ)
    · simp [nextState,hj,show i.val ≠ (L:ℕ)-1 by omega]
    · simp only [nextState,hj,↓reduceDIte]; simp only [show i.val = (L:ℕ)-1 by omega,↓reduceIte]
      ring
  · simp only [nextState,show ¬ ((L:ℕ)-1+1 < (L:ℕ)) by omega,↓reduceDIte]
    rw [Nat.cast_sub hl,Nat.cast_one]
    linarith [R.sum_le_total hD, show R.floorP s ≤ -((L:ℕ):ℝ) * R.total from min_le_right _ _]

end OWMR.Retail
