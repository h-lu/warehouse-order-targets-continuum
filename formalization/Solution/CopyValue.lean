module

public import Solution.CopySlots

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {a : R.Action} {h : ℝ}
  {C : R.Control L} {n : ℕ}

namespace Prepared

theorem copied_cost (H : R.Prepared h C) (hs : R.Reduced s) (ht : R.Reduced t)
    (ha : R.Allowed s a) (hb : R.Optimal h C.c C.V t a)
    (he : ∀ D ∈ R.box, C.V (R.nextState s a D) ≤ C.V (R.nextState t a D) +
      h * (R.pipeSum (R.nextState t a D) - R.pipeSum (R.nextState s a D))) :
    R.objective h C.V s a ≤ C.c + C.V t + h * (R.pipeSum t - R.pipeSum s) := by
  let k := h * (R.pipeSum t - R.front t - (R.pipeSum s - R.front s))
  have hi := (H.bellman.1 _ ht _ hb.1).1
  have hm := integral_mono_ae (H.bellman.1 _ hs _ ha).1
    (hi.add (integrable_const k)) (R.day_ae.mono fun D hd => by
      simpa only [Pi.add_apply,k,R.pipeSum_next,add_sub_add_right_eq_sub] using he D hd)
  simp only [Pi.add_apply,integral_add hi (integrable_const k),integral_const,probReal_univ,
    one_smul] at hm
  rw [hb.2]
  unfold objective cost allocationCost
  unfold k at hm
  linarith

theorem copy_value (H : R.Prepared h C) (hs : R.Reduced s) (ht : R.Reduced t)
    (hr : s.1 = t.1) (hn : n < (L:ℕ)) (hx : R.CopySlots n s t) :
    C.V s ≤ C.V t + h * (R.pipeSum t - R.pipeSum s) := by
  induction n generalizing s t with
  | zero =>
    have he : s = t := Prod.ext hr (funext fun _ => hx.rest _ (Nat.zero_le _))
    simp [he]
  | succ n ih =>
    have hb := H.opt ht
    have ha : R.Allowed s (C.f t) := ⟨⟨⟨hx.front.trans (R.sum_nonneg hb.1.2),
      hb.1.1.1.2.trans_eq (hx.last hn).symm⟩,hb.1.1.2.trans_eq hr.symm⟩,hb.1.2⟩
    have h' := H.copied_cost hs ht ha hb (fun D hd =>
      ih (R.next_reduced hs ha hd) (R.next_reduced ht hb.1 hd) rfl
        (by omega) (hx.move _ hd))
    linarith [(H.bellman.1 _ hs _ ha).2]

theorem copy_first (H : R.Prepared h C) (hs : R.Reduced s) (ht : R.Reduced t)
    (hx : R.Profile 0 s) (ha : R.Allowed s (C.f t)) :
    R.objective h C.V s (C.f t) ≤ C.c + C.V t + h * (R.pipeSum t - R.pipeSum s) := by
  have hb := H.opt ht
  refine H.copied_cost hs ht ha hb (fun D hd => ?_)
  have hm : R.CopySlots ((L:ℕ)-1) (R.nextState s (C.f t) D) (R.nextState t (C.f t) D) := by
    have he := copy_start t hx
    have h' : R.CopySlots ((L:ℕ)-1+1) s t := by rwa [Nat.sub_add_cancel L.pos]
    exact h'.move _ hd
  exact H.copy_value (R.next_reduced hs ha hd) (R.next_reduced ht hb.1 hd) rfl
    (Nat.sub_lt L.pos Nat.one_pos) hm

theorem copy_optimal (H : R.Prepared h C) (hs : R.Reduced s) (ht : R.Reduced t)
    (hx : R.Profile 0 s) (hy : R.Profile 0 t)
    (ha : R.Allowed s (C.f t)) (hb : R.Allowed t (C.f s)) :
    R.Optimal h C.c C.V s (C.f t) := by
  have h₁ := H.copy_first hs ht hx ha
  have h₂ := H.copy_first ht hs hy hb
  exact ⟨ha,le_antisymm (H.bellman.1 _ hs _ ha).2 (by linarith [(H.bellman.1 _ ht _ hb).2])⟩

end Prepared
end OWMR.Retail
