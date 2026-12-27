module

public import Solution.TrimSplit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {a : R.Action}
    {h C P B : ℝ} {F : ℕ → R.State L → ℝ} {n : ℕ}

theorem FiniteValues.trim (H : R.FiniteValues h 1 F) (hh : h ∈ R.rates)
    (hn : n ≤ (L:ℕ)) (hC : 0 ≤ C) (hs : R.Reduced s) (ht : R.Reduced t)
    (hb : R.Profile C s) (he : t.2 = s.2) (hr : ∀ i, min (s.1 i) C ≤ t.1 i) :
    F n t ≤ F n s := by
  induction n generalizing s t with
  | zero => rw [H.zero ht,H.zero hs]
  | succ n ih =>
    obtain ⟨a,ha,hp,ha'⟩ := H.choose_p (show n < (L:ℕ) by omega) hs
      (min_le_left _ (C - R.LA L))
    have hu := R.trim_allowed hC hb ha he hr
    rw [ha']
    refine (H.le n ht hu).trans (add_le_add (R.trimAt_cost hh hC ha he).1
      (integral_mono_ae (H.int n ht hu) (H.int n hs ha) ?_))
    filter_upwards [R.day_ae] with D hd
    have hq := R.trim_next ha he hd C
    exact ih (by omega) (R.next_reduced hs ha hd) (R.next_reduced ht hu hd)
      (R.profile_next hb (hp.trans_le (min_le_right _ _)) hd) hq.1 hq.2

theorem DispatchMin.cap (H : R.DispatchMin h F s a) (hf : R.FiniteValues h 1 F)
    (hh : h ∈ R.rates) (hC : 0 ≤ C) (hs : R.Reduced s)
    (hb : R.Profile C s) (hp : a.2 ≤ C - R.LA L) : ∀ i, a.1 i ≤ C := by
  have hu := R.trim_allowed hC hb H.1 rfl (fun _ => min_le_left _ _)
  let n := (L:ℕ)-1
  have hi := integral_mono_ae (hf.int n hs hu) (hf.int n hs H.1)
    (R.day_ae.mono fun D hd =>
      hf.trim hh (Nat.sub_le _ _) hC (R.next_reduced hs H.1 hd)
        (R.next_reduced hs hu hd) (R.profile_next hb hp hd)
        (R.trim_next H.1 rfl hd C).1 (R.trim_next H.1 rfl hd C).2)
  apply (R.trimAt_cost hh hC H.1 (t := s) rfl).2
  have h₁ := H.2.ge.trans (hf.dispatch_le hs hu)
  unfold objective at h₁
  unfold n at hi
  linarith

theorem Interior.boundary_next (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F)
    (hP : 0 < P) (hB : P + R.LA L + R.total < B)
    (hs : s ∈ R.compactStates L P B)
    (ha : R.Optimal (R.threshold L) (R.receipt L (R.threshold L) (R.edge L))
      (R.boundaryValue F) s a) {D : R.Vec} (hd : D ∈ R.box) :
    R.nextState s a D ∈ R.compactStates L P B := by
  obtain ⟨he,hm⟩ := H.dispatch hf hs.1 ha
  have hc := R.profile_iff.mpr hs.2.2.1
  have hp := (he.trans_le (R.boundaryP_bounds s).2.2).trans (R.edge_neg L.pos |>.le.trans hP.le)
  refine R.bounded_next hs.1 ?_ hp (fun i => ?_) hc ha.1 hd
  · rw [he,boundaryP]
    exact le_min hs.2.1 (by unfold LA edge; linarith [R.d_pos])
  · exact (add_le_add_left (hm.cap hf H.rate (add_pos hP (R.LA_pos _)).le hs.1 hc
      (by simpa using hp) i) _).trans hB.le

end OWMR.Retail
