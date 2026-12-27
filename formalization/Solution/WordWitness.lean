module

public import Solution.Straddle

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem word_proof (R : Retail) : R.wordGoal := by
  intro L h C H hn
  obtain ⟨s,hs⟩ := H.reset_state
  obtain ⟨k,κ,ε,v,x,y,j,i,hk,hκ,hj,hx,hy,E,hne,hx',hy',hf⟩ := H.change_window hs hn
  let P := fun z : Fin (C.m+k) → R.Vec => (C.f (C.after s z (C.m+k))).2
  have hc : ContinuousOn P (R.wordBox (C.m+k)) := H.p_cont hs.1 le_rfl
  obtain ⟨a,b,δ,ha,hab,hb,hδ,he⟩ :=
    straddle (hc.continuousAt hx.nhds) (hc.continuousAt hy.nhds) hne
  obtain ⟨l,u,S,hv⟩ := E.enlarge hx hy hx' hy' hδ
  let W : R.WordData C := ⟨k,κ,l,u,j,i,a,b,P⟩
  have hI : W.interval ⊆ Icc (-R.LA L) C.pbar := by
    have h₁ : P x ∈ Icc (-R.LA L) C.pbar := H.p_range (H.after_mem hs.1 hx.mem le_rfl)
    have h₂ : P y ∈ Icc (-R.LA L) C.pbar := H.p_range (H.after_mem hs.1 hy.mem le_rfl)
    exact Icc_subset_Icc ((le_min h₁.1 h₂.1).trans ha.le) (hb.le.trans (max_le h₁.2 h₂.2))
  have hg (z) (hz : z ∈ Icc l u) := hf z (S.sub hz) (hv z hz).1
  have hl := hg l ⟨le_rfl,S.le⟩
  have hu := hg u ⟨S.le,le_rfl⟩
  refine ⟨W,hk,hκ,hj,hab,hI,S,fun t ht r => ⟨(hl.pref t ht r).1,(hu.pref t ht r).2⟩,
    hc.mono S.sub,S.pos,fun w hw => ?_⟩
  obtain ⟨h₁,h₂⟩ := H.prefix_common hs.1 (hg _ hw)
  exact ⟨h₁,h₂,he _ _ (hv _ hw).2.1 (hv _ hw).2.2⟩

end OWMR.Retail
