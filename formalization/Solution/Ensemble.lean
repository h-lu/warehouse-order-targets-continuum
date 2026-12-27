module

public import Solution.Realization

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

variable (R : Retail) {L : ℕ+} {z : Seed} {Q : Measure (R.Process L)} {π : R.Plan L z}

def keep (s : R.State L) : R.Action := (s.1,R.back s)

@[fun_prop] theorem cont_keep : Continuous (R.keep (L := L)) := by unfold keep; fun_prop

theorem keep_allowed {s : R.State L} (hs : R.Reduced s) : R.Allowed s (R.keep s) :=
  ⟨⟨⟨hs.1.1,le_rfl⟩,le_rfl⟩,hs.2⟩

theorem repair_plan (π : R.Plan L z) :
    ∃ ρ : R.Plan L z, R.SafePlan ρ ∧ ∀ s ω,
      (∀ t, R.Allowed (R.path s π ω t).1 (R.path s π ω t).2) →
        R.path s ρ ω = R.path s π ω :=
  R.repair_rule R.nextState π (valid := R.Reduced) (good := fun sa => R.Allowed sa.1 sa.2)
    (R.closed_allowed L).measurableSet R.cont_keep.measurable (fun _ => R.keep_allowed)

theorem realize_reduced (hQ : R.Lawful Q) :
    IsProbabilityMeasure (R.initialLaw Q) ∧ (∀ᵐ s ∂R.initialLaw Q, R.Reduced s) ∧
      ∃ (z : Seed) (π : R.Plan L z), R.SafePlan π ∧ R.ensemble (R.initialLaw Q) π = Q := by
  have := hQ.1.1
  have hp : IsProbabilityMeasure (R.initialLaw Q) := by unfold initialLaw; infer_instance
  refine ⟨hp,(ae_map_iff (measurable_pi_apply 0).fst.fst.aemeasurable (R.closed_reduced _).measurableSet).mpr
    (hQ.2.mono fun _ hu => (hu 0).1),?_⟩
  obtain ⟨π,he⟩ := R.realize_causal (step := R.nextState) R.cont_nextState.measurable hQ.1
    (hQ.2.mono fun _ hu t => (hu t).2.2)
  obtain ⟨ρ,hρ,hr⟩ := R.repair_plan π
  refine ⟨randomSeed,ρ,hρ,Eq.trans (Measure.map_congr ?_) he⟩
  have h := hQ.2
  rw [← he] at h
  have hm := R.measurable_trajectory (step := R.nextState) R.cont_nextState.measurable π
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with w hw
  have hw' := hr w.1 w.2 (fun t => (hw t).2.1)
  change (fun t => (R.path w.1 ρ w.2 t,w.2.2 t)) = _
  rw [hw']
  rfl

theorem safe_path (hπ : R.SafePlan π) {s : R.State L} (hs : R.Reduced s)
    {ω : z.Ω × (ℕ → R.Vec)} (hω : ∀ t, ω.2 t ∈ R.box) (t : ℕ) :
    R.Reduced (R.path s π ω t).1 ∧ R.Allowed (R.path s π ω t).1 (R.path s π ω t).2 := by
  have ht : R.Reduced (R.path s π ω t).1 := by
    induction t with
    | zero => exact hs
    | succ t ih =>
      rw [R.path_step]
      exact R.next_reduced ih (hπ t ω.1 (history R.nextState s π ω t) ih) (hω t)
  exact ⟨ht,hπ t ω.1 (history R.nextState s π ω t) ht⟩

theorem safe_follows (hπ : R.SafePlan π) {s : R.State L} (hs : R.Reduced s) :
    R.Follows R.Reduced R.Allowed s π :=
  (R.experiment_ae z).mono fun _ hω => R.safe_path hπ hs hω

theorem safe_ensemble {ν : Measure (R.State L)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ s ∂ν, R.Reduced s) (hπ : R.SafePlan π) :
    R.Lawful (R.ensemble ν π) := by
  have hm := R.measurable_trajectory (step := R.nextState) R.cont_nextState.measurable π
  refine ⟨R.random_fresh (step := R.nextState) R.cont_nextState.measurable ν π,?_⟩
  have he := R.random_evolves (step := R.nextState) R.cont_nextState.measurable ν π
  have hb : ∀ᵐ u ∂R.ensemble ν π, ∀ t, R.Reduced (u t).1.1 ∧ R.Allowed (u t).1.1 (u t).1.2 := by
    refine (ae_map_iff hm.aemeasurable ?_).mpr ?_
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun t =>
        (R.closed_reduced_graph _).measurableSet.preimage (measurable_pi_apply t).fst
    · filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hν,
        measurePreserving_snd.quasiMeasurePreserving.ae (R.experiment_ae z)] with w hs hw
      exact R.safe_path hπ hs hw
  exact (hb.and he).mono fun _ hu t => ⟨(hu.1 t).1,(hu.1 t).2,hu.2 t⟩

theorem reducedRealization_proof : R.reducedRealizationGoal := by
  intro L
  refine ⟨fun _ _ _ => R.induced_lawful,fun Q => ⟨R.realize_reduced,?_⟩⟩
  rintro ⟨hp,hν,z,π,hπ,hq⟩
  rw [← hq]
  exact R.safe_ensemble hν hπ

end OWMR.Retail
