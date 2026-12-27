module

public import Solution.Append

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

namespace Ready
variable (H : R.Ready h C)
include H

theorem q_cont : ContinuousOn C.q C.bandSet :=
  R.cont_order.comp_continuousOn (continuousOn_id.prodMk H.cont)

theorem after_mem (hs : s ∈ C.bandSet) (hw : w ∈ R.wordBox n) (hk : k ≤ n) :
    C.after s w k ∈ C.bandSet := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [C.after_succ w s hk]
    exact H.near.update (ih (by omega)) (hw _)

theorem after_cont (hs : s ∈ C.bandSet) (hk : k ≤ n) :
    ContinuousOn (fun w : Fin n → R.Vec => C.after s w k) (R.wordBox n) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    have hl : k ≤ n := by omega
    have hf := H.cont.comp' (ih hl) (fun _ hw => H.after_mem hs hw hl)
    simp only [C.after_succ _ s hk]
    exact R.cont_nextState.comp_continuousOn (((ih hl).prodMk hf).prodMk
      (continuous_apply _).continuousOn)

theorem p_cont (hs : s ∈ C.bandSet) (hk : k ≤ n) :
    ContinuousOn (fun w : Fin n → R.Vec => (C.f (C.after s w k)).2) (R.wordBox n) :=
  (H.cont.comp' (H.after_cont hs hk) (fun _ hw => H.after_mem hs hw hk)).snd

theorem q_word_cont (hs : s ∈ C.bandSet) (hk : k ≤ n) :
    ContinuousOn (fun w : Fin n → R.Vec => C.q (C.after s w k)) (R.wordBox n) :=
  H.q_cont.comp' (H.after_cont hs hk) (fun _ hw => H.after_mem hs hw hk)

theorem p_range (hs : s ∈ C.bandSet) : (C.f s).2 ∈ Icc (-R.LA L) C.pbar := by
  have hx := H.prep.eqn.2.2.2.2 _ hs.1.1 _ (H.prep.opt hs.1.1)
  refine ⟨le_trans ?_ hx.1,hx.2.1⟩
  exact le_min hs.1.2.1 (by rw [LA,neg_mul])

theorem q_upper (hs : s ∈ C.bandSet) : 0 < C.q (C.update s R.A) := by
  have hx := H.near.update hs R.upper_box
  have hu := H.near.upper hx.1 (H.prep.opt hx.1.1)
  have hl := (H.p_range hs).1
  rw [Control.q,order,Control.update,R.next_back,sub_pos]
  apply lt_of_le_of_lt hu
  change R.edge L + C.δ < (C.f s).2 + R.total
  unfold edge
  unfold LA at hl
  linarith [H.near.bound]

theorem reset_state : ∃ s, R.ResetState C s := by
  choose v hv hv' using fun i => exists_between (H.rect.side i).2.1
  have hw : ∀ _ : Fin C.m, v ∈ C.U := fun _ i => ⟨hv i,hv' i⟩
  obtain ⟨x,hx,hq,he⟩ := H.merge (fun _ => v) hw
  exact ⟨x,hx,hq,_,hw,he⟩

end Ready
end OWMR.Retail
