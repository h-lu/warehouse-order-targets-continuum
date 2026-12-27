module

public import Solution.SegmentRun

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

theorem Lawful.demand_stream {Q : Measure (R.Process L)} (hq : R.Lawful Q) :
    MeasurePreserving (fun u => fun t => (u t).2) Q R.stream := by
  have := hq.1.1
  simpa only [Function.comp_def,zero_add] using measurePreserving_snd.comp (R.fresh_future hq.1 0)

theorem Ready.locked_law (H : R.Ready h C) (hs : R.ResetState C s) (hl : R.LocalConstancy C s)
    {μ : Measure (R.Pair L)} (hu : R.Minimizes h μ) : ∀ᵐ sa ∂μ, sa.2.2 = C.fullLevel s := by
  let X := {x ∈ C.bandSet | (C.f x).2 = C.fullLevel s}
  have hc : IsClosed X := H.prep.bandCompact.isClosed.isClosed_eq H.cont.snd continuousOn_const
  obtain ⟨Q,_,_,_,hq,_⟩ := (R.stationary_proof _ _ hu.1.1).1
  have hx : μ.fst.support ⊆ X := by
    apply R.stationary_subset hq hc
    filter_upwards [hq.1.demand_stream.quasiMeasurePreserving.ae (H.locked_band hs hl),
      H.stationary_path hu hq] with u hd he
    filter_upwards [hd (u 0).1.1 he.1] with j hj
    exact (congrArg (fun q => q.1.1) (congrFun he.2 j)) ▸ hj
  have hm : ∀ᵐ sa ∂μ, sa.1 ∈ X :=
    ae_of_ae_map measurable_fst.aemeasurable
      ((show ∀ᵐ x ∂μ.fst, x ∈ μ.fst.support from Measure.support_mem_ae).mono fun _ ht => hx ht)
  filter_upwards [hm,H.on_graph hu] with sa ha hb
  exact (congrArg Prod.snd hb.2).trans ha.2

theorem segment_proof (R : Retail) : R.segmentGoal := by
  intro L h C H s hs hl
  obtain ⟨μ,hu,_⟩ := H.prep.best_law
  exact ⟨fun _ _ hw => ⟨H.q_upper (H.after_mem hs.1 hw le_rfl),H.level_after hs hl hw,
    H.segment_cap hs hl hw⟩,H.locked_stream hs hl,μ,hu,H.locked_law hs hl hu⟩

theorem Ready.varies (H : R.Ready h C) (hn : R.NoConstant L h) (hs : R.ResetState C s) :
    ¬ R.LocalConstancy C s := by
  intro hl
  obtain ⟨μ,hu,hp⟩ := (R.segment_proof L h C H s hs hl).2.2
  exact hn μ hu _ hp

end OWMR.Retail
