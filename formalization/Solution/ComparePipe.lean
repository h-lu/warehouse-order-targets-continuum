module

public import Solution.MidValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t z : R.State L} {a b : R.Action} {D : R.Vec}
    {h d : ℝ} {C : R.Control L} {k : ℕ}

/-- Bounds required for strict convexity, before establishing uniqueness. -/
structure InteriorActions (R : Retail) {L : ℕ+} (h : ℝ) (C : R.Control L) : Prop where
  near : R.NearOrders h C
  margin : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ C.bandSet, ∀ a, R.Optimal h C.c C.V s a →
    ∀ i, R.u i h - a.1 i ∈ Icc ε (R.endpoint i - ε)

theorem InteriorActions.same_split (H : R.InteriorActions h C)
    (hs : s ∈ C.bandSet) (ht : t ∈ C.bandSet)
    (ha : R.Optimal h C.c C.V s a) (hb : R.Optimal h C.c C.V t b)
    (he : R.AffinePair C.V s t) :
    a.1 = b.1 ∧ ∀ D ∈ R.box, R.AffinePair C.V (R.nextState s a D) (R.nextState t b D) := by
  obtain ⟨hc,hD⟩ := H.near.prepared.midpoint hs.1.1 ht.1.1 ha hb he
  obtain ⟨ε,hε,hv⟩ := H.margin
  refine ⟨by_contra fun hn => ?_,hD⟩
  exact (R.strict_mix H.near.prepared.rate
    (fun i => ⟨ha.1.2 i,sub_nonneg.mp (hε.le.trans (hv _ hs _ ha i).1)⟩)
    (fun i => ⟨hb.1.2 i,sub_nonneg.mp (hε.le.trans (hv _ ht _ hb i).1)⟩)
    hn s t one_half_pos one_half_pos (by norm_num)).ne hc

/-- Compare a lower trajectory s to a feasible trial z. The single raised
slot at distance k agrees with the higher optimal trajectory t. -/
structure SharedSlot (R : Retail) {L : ℕ+} (s t z : R.State L) (k : ℕ) (d : ℝ) : Prop where
  trial : R.Reduced z
  pos : 0 ≤ d
  index : k < (L:ℕ)
  store : z.1 = s.1
  pipe : ∀ i : Fin L, z.2 i = s.2 i + if i.val = k then d else 0
  other : z.2 ⟨k,index⟩ = t.2 ⟨k,index⟩

namespace SharedSlot

theorem front (H : R.SharedSlot s t z k d) :
    R.front z = R.front s + if k = 0 then d else 0 := by
  simpa only [Retail.front,eq_comm (a := (0:ℕ))] using H.pipe ⟨0,L.pos⟩

theorem allowed (H : R.SharedSlot s t z k d) (ha : R.Allowed s a)
    (hb : R.Allowed t b) (he : a.1 = b.1) : R.Allowed z a := by
  refine ⟨⟨⟨?_,ha.1.1.2.trans ?_⟩,ha.1.2.trans_eq H.store.symm⟩,ha.2⟩
  · by_cases hk : k = 0
    · subst k
      rw [show R.front z = R.front t from H.other,he]
      exact hb.1.1.1
    · simpa only [H.front,hk,↓reduceIte,add_zero] using ha.1.1.1
  · unfold back
    rw [H.pipe]
    exact le_add_of_nonneg_right (by split; exacts [H.pos,le_rfl])

theorem first (H : R.SharedSlot s t z 0 d) (a : R.Action) (D : R.Vec) :
    R.nextState z a D = R.nextState s a D := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [nextState]
  split <;> simp [H.pipe]

theorem step (H : R.SharedSlot s t z (k+1) d) (ha : R.Allowed s a)
    (hb : R.Allowed t b) (he : a.1 = b.1) (hd : D ∈ R.box) :
    R.SharedSlot (R.nextState s a D) (R.nextState t b D) (R.nextState z a D) k d := by
  have hi := H.index
  refine ⟨R.next_reduced H.trial (H.allowed ha hb he) hd,H.pos,by omega,rfl,fun i => ?_,?_⟩
  · by_cases hj : i.val+1 < (L:ℕ)
    · simp only [nextState,hj,↓reduceDIte,H.pipe,Nat.add_right_cancel_iff]; ring
    · simp [nextState,hj,show i.val ≠ k by omega]
  · simp only [nextState,hi,↓reduceDIte,H.other]

end SharedSlot

end OWMR.Retail
