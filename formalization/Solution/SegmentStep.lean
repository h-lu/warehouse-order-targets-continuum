module

public import Solution.WordControl

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

namespace Control

def fullLevel (C : R.Control L) (s : R.State L) := (C.f (C.update s R.A)).2

end Control

namespace Ready

variable (H : R.Ready h C) (hs : R.ResetState C s) (hl : R.LocalConstancy C s)
include H hs hl

theorem segment_cap (hw : w ∈ R.wordBox n) (D : R.Vec) (hd : D ∈ R.box) :
    let x := C.after s w n
    (C.f (C.update x D)).2 = min (C.fullLevel x) ((C.f x).2 + ∑ i, D i) := by
  intro x
  have hx : x ∈ C.bandSet := H.after_mem hs.1 hw le_rfl
  have hc : Continuous (C.update x) :=
    R.cont_nextState.comp (show Continuous fun E : R.Vec => ((x,C.f x),E) by fun_prop)
  have hf := H.cont.comp' hc.continuousOn (fun _ he => H.near.update hx he)
  refine R.min_cap (f := fun E => (C.f (C.update x E)).2) hf.snd ?_ ?_ D hd
  · intro E hE
    rw [← R.next_back]
    exact (H.prep.feasible (H.near.update hx hE).1.1).1.1.2
  intro E hE he
  let g := fun y : R.Vec => Fin.snoc (α := fun _ => R.Vec) w y
  have hg : Continuous g := R.cont_snoc continuous_const continuous_id
  have hm : MapsTo g R.box (R.wordBox (n+1)) := fun _ hy => R.box_snoc hw hy
  have hp : 0 < C.q (C.after s (g E) (n+1)) := by
    unfold g
    rw [C.after_snoc,Control.q,order,sub_pos]
    exact he.trans_eq (R.next_back _ _ _).symm
  have hu := hl _ (by omega) _ (hm hE) hp
  filter_upwards [(hg.continuousWithinAt.tendsto_nhdsWithin hm).eventually hu] with y hy
  simp only [g,C.after_snoc] at hy
  exact hy

theorem level_after (hw : w ∈ R.wordBox n) (hn : C.m ≤ n) :
    C.fullLevel (C.after s w n) = C.fullLevel s := by
  let f := fun v : Fin n → R.Vec => C.fullLevel (C.after s v n)
  let g := fun v : Fin n → R.Vec => Fin.snoc (α := fun _ => R.Vec) v R.A
  have hg : Continuous g := R.cont_snoc continuous_id continuous_const
  have hm : MapsTo g (R.wordBox n) (R.wordBox (n+1)) := fun _ hv => R.box_snoc hv R.upper_box
  have he (v) : (C.f (C.after s (g v) (n+1))).2 = f v := by unfold g; rw [C.after_snoc]; rfl
  have hf : ContinuousOn f (R.wordBox n) := by
    have hc := (H.p_cont hs.1 le_rfl).comp' hg.continuousOn hm
    simp only [he] at hc
    exact hc
  have hu (v) (hv : v ∈ R.wordBox n) (_ : f v = C.fullLevel s) :
      ∀ᶠ v' in 𝓝[R.wordBox n] v, f v' = f v := by
    have hp : 0 < C.q (C.after s (g v) (n+1)) := by
      unfold g
      rw [C.after_snoc]
      exact H.q_upper (H.after_mem hs.1 hv le_rfl)
    have hloc := hl _ (by omega) _ (hm hv) hp
    filter_upwards [(hg.continuousWithinAt.tendsto_nhdsWithin hm).eventually hloc] with y hy
    rw [he,he] at hy
    exact hy
  have hy : ∃ v ∈ R.wordBox n, C.after s v n = s := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨v,hv,hx⟩ := hs.2.2
    rw [hj]
    have hy : (fun _ : Fin j => R.A) ∈ R.wordBox j := fun _ => R.upper_box
    exact ⟨_,R.box_append hy (v := v) (fun i => H.rect.sub (hv i)),
      (C.after_append _ _ _).trans (hx _ (H.after_mem hs.1 hy le_rfl))⟩
  obtain ⟨v,hv,hy⟩ := hy
  exact constant_level (f := f) (x := v) (y := w) (R.wordBox_connected n) Subset.rfl hf hu hv (congrArg C.fullLevel hy) hw

end Ready
end OWMR.Retail
