module

public import Solution.Rectangle

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {D : R.Vec}

/-- Sufficient inequalities on a demand rectangle, independent of the word length. -/
structure ResetData (R : Retail) {L : ℕ+} (h : ℝ) (C : R.Control L) : Prop where
  inside : R.InsideBox C.lo C.hi C.ρ
  low : 3*C.δ < ∑ i, C.lo i
  high : (∑ i, C.hi i) + 3*C.δ < R.total - R.d
  actions : R.InteriorActions h C
  small : ∀ s ∈ C.bandSet, R.front s ≤ 0 → ∀ i, (C.f s).1 i < C.ρ

def Deep (R : Retail) {L : ℕ+} (C : R.Control L) (s : R.State L) :=
  s ∈ C.bandSet ∧ R.Profile 0 s ∧ (∀ i, 2*C.ρ < s.1 i) ∧ R.edge L + 2*C.δ ≤ R.back s

namespace ResetData

variable (H : R.ResetData h C)
include H

theorem falls (hs : s ∈ C.bandSet) (hd : D ∈ C.U) :
    C.update s D ∈ C.bandSet ∧ R.Profile 0 (C.update s D) ∧ ∀ i, 2*C.ρ < (C.update s D).1 i := by
  have ha := H.actions.near.prepared.opt hs.1.1
  have hp := H.actions.near.upper hs.1 ha
  have ht := (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hd i).2.le)
  refine ⟨H.actions.near.update hs (H.inside.sub hd),fun j => ?_,fun i => ?_⟩
  · have hcap := R.shift_cap (R.band_iff.mp hs).2.1 (a := C.f s)
      (by simpa only [edge,LA,sub_add_eq_add_sub] using hp) D j
    unfold Control.update
    linarith [H.high,H.actions.near.pos]
  · exact ((H.inside.side i).1.trans (hd i).1).trans_le (le_add_of_nonneg_left (ha.1.2 i))

theorem ships (hs : s ∈ C.bandSet) (hd : D ∈ C.U) (i : Fin R.n) :
    C.ρ < (R.decode (C.update s D) (C.f (C.update s D))).2 i := by
  obtain ⟨hx,hf,hr⟩ := H.falls hs hd
  simp only [decode,Pi.sub_apply]
  linarith [hr i,H.small _ hx hf.front i]

theorem increases (hs : s ∈ C.bandSet) (hd : D ∈ C.U) :
    min (R.back s) (R.edge L) + 2*C.δ ≤ R.back (C.update s D) := by
  have he := (abs_lt.mp (H.actions.near.near _ hs.1 _
    (H.actions.near.prepared.opt hs.1.1))).1
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hd i).1.le
  rw [Control.update,R.next_back]
  unfold boundaryP at he
  linarith [H.low]

theorem cross (hs : R.Deep C s) (ht : R.Deep C t) : R.Allowed s (C.f t) := by
  have ha := H.actions.near.prepared.opt ht.1.1.1
  refine ⟨⟨⟨hs.2.1.front.trans (R.sum_nonneg ha.1.2),?_⟩,fun i => ?_⟩,ha.1.2⟩
  · linarith [H.actions.near.upper ht.1.1 ha,hs.2.2.2,H.actions.near.pos]
  · linarith [H.small _ ht.1 ht.2.1.front i,hs.2.2.1 i,H.inside.pos]

theorem common (hs : R.Deep C s) (ht : R.Deep C t) : C.f s = C.f t := by
  have hp := H.actions.near.prepared
  exact H.actions.unique hs.1 (hp.opt hs.1.1.1)
    (hp.copy_optimal hs.1.1.1 ht.1.1.1 hs.2.1 ht.2.1 (H.cross hs ht) (H.cross ht hs))

theorem buys (hs : R.Deep C s) : 0 < C.q s :=
  sub_pos.mpr (by
    have h := H.actions.near.upper hs.1.1 (H.actions.near.prepared.opt hs.1.1.1)
    linarith [hs.2.2.2,H.actions.near.pos])

end ResetData
end OWMR.Retail
