module

public import Solution.Vanishing

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {V : R.State L → ℝ} {c h : ℝ}
  {S K : ℝ → ℝ} {s : R.State L} {a : R.Action}

theorem objective_dp (h : ℝ) (V : R.State L → ℝ) (s : R.State L) (a : R.Action) :
    R.objective h V s a = R.dp h 1 V s a := by simp [objective,dp]

theorem objective_cont (h : ℝ) (hv : ContinuousOn V {s | R.Reduced s}) :
    ContinuousOn (fun x => R.objective h V x.1 x.2) (R.domain L) := by
  simp only [R.objective_dp]
  exact R.dp_continuous h 1 hv

theorem bellman_stage (hb : R.Bellman h c V) :
    R.Stage h 1 (fun s => c + V s) V := by
  refine ⟨fun s hs a ha => (hb.1 _ hs _ ha).1,fun s hs a ha => ?_,fun s hs => ?_⟩
  · rw [← R.objective_dp]; exact (hb.1 _ hs _ ha).2
  · obtain ⟨f,hf⟩ := hb.2
    exact ⟨f s,(hf.2 s hs).1,(hf.2 s hs).2.trans (R.objective_dp _ _ _ _)⟩

theorem Vanishing.bellman {R : Retail} {V : R.State L → ℝ} {β m v}
    (H : R.Vanishing h c V S K β m v) : R.Bellman h c V := by
  have hc := R.local_continuous H.localBounds
  refine ⟨fun _ hs _ ha => ⟨R.next_integrable hc hs ha,H.le hs ha⟩,?_⟩
  obtain ⟨f,hf,hf'⟩ := R.measurable_choice
    (((R.objective_cont h hc).mono R.restricted_sub).lowerSemicontinuousOn)
  refine ⟨f,hf,fun s hs => ⟨(hf' _ hs).1.1,le_antisymm (H.le hs (hf' _ hs).1.1) ?_⟩⟩
  obtain ⟨a,ha,he⟩ := H.eq hs
  exact ((hf' s hs).2 _ ha).trans_eq he.symm

theorem Vanishing.constructed {R : Retail} {V : R.State L → ℝ} {β m v}
    (H : R.Vanishing h c V S K β m v) : R.Constructed h c V := by
  refine ⟨H.discountLimit,H.bellman,fun _ => H.nonneg,H.convex,fun B => ?_⟩
  have hb := H.localBounds (max B 0) (le_max_right _ _)
  exact ⟨_,hb.2.1,fun _ _ hs ht hs' ht' => hb.2.2.2 _ _ hs ht
    (hs'.trans (le_max_left _ _)) (ht'.trans (le_max_left _ _))⟩

theorem optimal_cost (_hb : R.Bellman h c V) (hv : ∀ s, R.Reduced s → 0 ≤ V s)
    (hs : R.Reduced s) (ha : R.Optimal h c V s a) : R.cost h s a ≤ V s + c := by
  rw [add_comm,ha.2]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae (R.day_ae.mono fun _ hd =>
    hv _ (R.next_reduced hs ha.1 hd)))

theorem equation_proof : R.equationGoal := by
  intro L I hI
  obtain ⟨_,_,S,K,_,_,_,hs⟩ := R.span_proof L I hI
  obtain ⟨d,hd,hc⟩ := hI.coercive
  let P := R.totalEnd + d * (S (R.volumeCap L) + 1 + R.trialGain L)
  let M := fun B => R.totalEnd + d * (S B + R.trialGain L)
  refine ⟨P,M,S,K,fun h hh => ?_⟩
  have hr := hI.rate hh
  obtain ⟨g,V,β,m,v,H,hg,hu⟩ := R.vanishing L (Γ := R.trialGain L) (S := S) (K := K) hr
    (fun β hβ m V H => ⟨R.trial_bound hr ⟨by linarith [hβ.1],hβ.2⟩ H,
      (hs _ hh β hβ m V H).2.1⟩)
  have hS := (H.localBounds _ (R.volumeCap_pos L).le).1
  have hP : 0 < P := add_pos_of_nonneg_of_pos R.totalEnd_nonneg
    (mul_pos hd (add_pos (add_pos_of_nonneg_of_pos hS one_pos) (R.trial_pos _)))
  refine ⟨g,V,H.constructed,hg,hP,H.localBounds,fun s h' a ha =>
    R.bounded_orders (S := S) (m := 0) hr (hc _ hh)
      (fun B hB => (H.localBounds B hB).1) ?_ (R.bellman_stage H.bellman) ?_
      one_pos h' ha.1 (ha.2.trans (R.objective_dp _ _ _ _))⟩
  · intro B hB s hs' hb
    rw [sub_zero]; exact ((H.localBounds B hB).2.2.1 s hs' hb).2
  · intro x hx b hb he
    rw [sub_zero]
    have ho : R.Optimal h g V x b := ⟨hb,he.trans (R.objective_dp _ _ _ _).symm⟩
    exact (R.optimal_cost H.bellman (fun _ => H.nonneg) hx ho).trans (add_le_add_right hu _)

end OWMR.Retail
