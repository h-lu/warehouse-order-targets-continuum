module

public import Solution.ComparePipe

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t z : R.State L} {a b : R.Action} {D : R.Vec}
    {h d : ℝ} {C : R.Control L} {k : ℕ}

theorem Prepared.compare (H : R.Prepared h C) (hs : R.Reduced s)
    (ha : R.Optimal h C.c C.V s a) (ht : R.Reduced t) (hb : R.Allowed t b)
    {u v : ℝ} (hc : R.cost h t b + u ≤ R.cost h s a)
    (hv : ∀ D ∈ R.box, C.V (R.nextState t b D) + v ≤ C.V (R.nextState s a D)) :
    C.V t + (u+v) ≤ C.V s := by
  have he := R.dp_compare zero_le_one (H.bellman.1 _ ht _ hb).1 (H.bellman.1 _ hs _ ha.1).1 hc hv
  rw [← R.objective_dp,← R.objective_dp,one_mul] at he
  linarith [ha.2,(H.bellman.1 _ ht _ hb).2]

namespace InteriorActions

theorem saving (H : R.InteriorActions h C) (hs : s ∈ C.bandSet) (ht : t ∈ C.bandSet)
    (he : R.AffinePair C.V s t) (hr : R.SharedSlot s t z k d) :
    C.V z + h * d ≤ C.V s := by
  induction k generalizing s t z with
  | zero =>
    have ha := H.near.prepared.opt hs.1.1
    have hb := H.near.prepared.opt ht.1.1
    have htrial := hr.allowed ha.1 hb.1 (H.same_split hs ht ha hb he).1
    simpa only [add_zero] using H.near.prepared.compare hs.1.1 ha hr.trial htrial
      (u := h * d) (v := 0)
      (by simp only [cost,allocationCost,hr.front,↓reduceIte]; linarith)
      (fun D _ => by rw [hr.first,add_zero])
  | succ k ih =>
    have ha := H.near.prepared.opt hs.1.1
    have hb := H.near.prepared.opt ht.1.1
    obtain ⟨hsp,hD⟩ := H.same_split hs ht ha hb he
    simpa only [zero_add] using H.near.prepared.compare hs.1.1 ha hr.trial
      (hr.allowed ha.1 hb.1 hsp) (u := 0) (v := h*d) (by simp [cost,hr.front])
      (fun D hd => ih (H.near.inv hs ha hd) (H.near.inv ht hb hd)
        (hD D hd) (hr.step ha.1 hb.1 hsp hd))

theorem no_gap (H : R.InteriorActions h C) (hs : s ∈ C.bandSet)
    (ha : R.Optimal h C.c C.V s a) (hb : R.Optimal h C.c C.V s b)
    (hp : a.2 ≤ b.2) : b.2 ≤ a.2 := by
  obtain ⟨he,hu⟩ := H.same_split hs hs ha hb (R.affine_self _ _)
  have hx (D) (hd : D ∈ R.box) : R.SharedSlot (R.nextState s a D) (R.nextState s b D)
      (R.nextState s b D) ((L:ℕ)-1) (b.2 - a.2) := by
    have hl := L.pos
    refine ⟨R.next_reduced hs.1.1 hb.1 hd,sub_nonneg.mpr hp,by omega,by simp [nextState,he],
      fun i => ?_,rfl⟩
    by_cases hj : i.val+1 < (L:ℕ)
    · simp [nextState,hj,show i.val ≠ (L:ℕ)-1 by omega]
    · simp only [nextState,hj,↓reduceDIte]
      simp only [show i.val = (L:ℕ)-1 by omega,↓reduceIte]
      ring
  have hle := H.near.prepared.compare hs.1.1 ha hs.1.1 hb.1 (u := 0)
    (by simp [cost,he]) (fun D hd => H.saving (H.near.inv hs ha hd)
      (H.near.inv hs hb hd) (hu D hd) (hx D hd))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith : h*(b.2-a.2) ≤ 0)
    H.near.prepared.rate.1)

theorem unique (H : R.InteriorActions h C) (hs : s ∈ C.bandSet)
    (ha : R.Optimal h C.c C.V s a) (hb : R.Optimal h C.c C.V s b) : a = b := by
  refine Prod.ext (H.same_split hs hs ha hb (R.affine_self _ _)).1 ?_
  rcases le_total a.2 b.2 with h|h
  · exact le_antisymm h (H.no_gap hs ha hb h)
  · exact le_antisymm (H.no_gap hs hb ha h) h

end InteriorActions
end OWMR.Retail
