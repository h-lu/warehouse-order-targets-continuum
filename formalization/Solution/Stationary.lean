module

public import Solution.StationaryRule
public import Solution.CommonGain

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

variable (R : Retail) {L : ℕ+} {μ : Measure (R.Pair L)} {K : Kernel (R.State L) R.Action}
  {F : R.State L → I → R.Action}

theorem markov_stationary (hi : R.Invariant μ) [IsMarkovKernel K] (hK : μ.fst.compProd K = μ)
    (hf : Measurable (Function.uncurry F)) (he : ∀ s, volume.map (F s) = K s) :
    let Q := R.ensemble μ.fst (R.markovRule F hf)
    R.Stationary μ Q ∧ R.ConditionalActions Q K := by
  have := hi.1
  let π := R.markovRule F hf
  let Q := R.ensemble μ.fst π
  have hstat (t : ℕ) : Q.map (fun u j => u (t+j)) = Q := R.time_invariant hi hK hf he t
  have hm (t : ℕ) : R.marginal Q t = μ := by
    have h := R.initial_pair hi hK hf he
    change R.marginal Q 0 = μ at h
    rw [marginal,← hstat t,Measure.map_map (by fun_prop) (by fun_prop)] at h
    exact h
  have hevol : R.evolves R.nextState Q :=
    R.random_evolves (step := R.nextState) R.cont_nextState.measurable _ _
  have hg : ∀ᵐ u ∂Q, ∀ t, R.Reduced (u t).1.1 ∧ R.Allowed (u t).1.1 (u t).1.2 := by
    apply ae_all_iff.mpr
    intro t
    have h := hi.2.1
    rw [← hm t] at h
    exact ae_of_ae_map (measurable_pi_apply t).fst.aemeasurable h
  refine ⟨⟨⟨R.random_fresh (step := R.nextState) R.cont_nextState.measurable μ.fst π,
    (hg.and hevol).mono fun _ hu t => ⟨(hu.1 t).1,(hu.1 t).2,hu.2 t⟩⟩,hm,hstat⟩,?_⟩
  let K' : ∀ t, Kernel (R.Obs (R.State L) R.Action t) R.Action :=
    fun _ => K.comap Prod.snd measurable_snd
  exact R.random_samples (step := R.nextState) (K := K') (F := fun _ x u => F x.2 u)
    R.cont_nextState.measurable μ.fst
    (fun _ => hf.comp (measurable_fst.snd.prodMk measurable_snd))
    (fun _ => by unfold K'; infer_instance) (fun _ x => he x.2)

theorem target_apply (μ : Measure (R.Pair L)) (h : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    R.targets h μ B = μ {sa | R.U h - sa.2.2 ∈ B ∧ 0 < R.order sa.1 sa.2} := by
  rw [targets,Measure.map_apply (by fun_prop) hB,
    Measure.restrict_apply (hB.preimage (by fun_prop))]
  rfl

theorem target_le (μ : Measure (R.Pair L)) [IsProbabilityMeasure μ] (h : ℝ) :
    R.targets h μ univ ≤ 1 := by
  rw [R.target_apply μ h MeasurableSet.univ]
  exact prob_le_one

theorem stationary_proof : R.stationaryGoal := by
  intro L μ hi
  have := hi.1
  constructor
  · let K := μ.condKernel
    have hK := μ.disintegrate K
    obtain ⟨F,hf,he⟩ := K.exists_measurable_map_eq_unitInterval
    have hs := R.markov_stationary hi hK hf he
    exact ⟨_,K,inferInstance,hK,hs⟩
  · exact fun h => ⟨by unfold targets; infer_instance,R.target_le μ h,fun _ => R.target_apply μ h⟩

end OWMR.Retail

namespace OWMR.Tasks

theorem physical_proof (R : Retail) : physical R :=
  ⟨R.information_proof,R.realization_proof,R.lawValue_proof,R.reducedRealization_proof,
    R.stationary_proof,R.timing_proof,R.conditional_shift_proof,R.sandwich_proof,
    R.coordinates_proof,R.simulation_proof,R.clipping_proof⟩

end OWMR.Tasks
