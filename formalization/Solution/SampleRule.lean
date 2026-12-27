module

public import Solution.Draws

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {step : S → A → R.Vec → S} {ν : Measure S}
  {F : ∀ t, R.Obs S A t → I → A} {K : ∀ t, Kernel (R.Obs S A t) A}

theorem before_draw (step : S → A → R.Vec → S)
    (hf : ∀ t, Measurable (Function.uncurry (F t))) (t : ℕ) (w : R.Inputs S randomSeed) :
    R.obs t (R.trajectory step (R.sampleRule F hf)
      (R.drawInputs (w.1,w.2.2,fun i : Fin t => w.2.1 i.val))) =
    R.obs t (R.trajectory step (R.sampleRule F hf) w) := by
  rw [R.trajectory_obs,R.trajectory_obs]
  apply congrArg
  refine R.history_congr (fun j hj H => ?_) (fun j _ => rfl)
  simp only [sampleRule,drawInputs,dite_eq_left hj]

theorem obs_draw
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hf : ∀ t, Measurable (Function.uncurry (F t))) (t : ℕ) :
    MeasurePreserving (fun w : R.Inputs S randomSeed =>
      (R.obs t (R.trajectory step (R.sampleRule F hf) w),w.2.1 t))
      (ν.prod (R.experiment randomSeed))
      (((R.randomRecord step ν (R.sampleRule F hf)).map (R.obs t)).prod volume) := by
  have hm := R.measurable_trajectory hs (R.sampleRule F hf)
  let f := fun x : S × (ℕ → R.Vec) × (Fin t → I) =>
    R.obs t (R.trajectory step (R.sampleRule F hf) (R.drawInputs x))
  have hmf : Measurable f := (R.measurable_obs t).comp (hm.comp (R.measurable_drawInputs t))
  have he := joint_factor (factor_draw ν R.stream t) hmf
  rw [randomRecord,Measure.map_map (R.measurable_obs t) hm]
  simp only [f,R.before_draw] at he
  exact he

theorem random_samples
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hf : ∀ t, Measurable (Function.uncurry (F t))) (hK : ∀ t, IsMarkovKernel (K t))
    (he : ∀ t x, volume.map (F t x) = K t x) :
    R.Samples (R.randomRecord step ν (R.sampleRule F hf)) K := by
  intro t
  have := hK t
  have hm := R.measurable_trajectory hs (R.sampleRule F hf)
  have hd := R.obs_draw hs ν hf t
  have hp := (R.random_fresh hs ν (R.sampleRule F hf)).1
  have hw := (sample_joint (hf t) (he t)).comp hd
  refine Eq.trans ?_ hw.map_eq
  rw [randomRecord,Measure.map_map (R.measurable_chosen _) hm]
  exact congrArg (fun f => (ν.prod (R.experiment randomSeed)).map f) (funext fun w => by
    refine Prod.ext rfl ?_
    change (R.trajectory step (R.sampleRule F hf) w t).1.2 =
      F t (R.obs t (R.trajectory step (R.sampleRule F hf) w)) (w.2.1 t)
    rw [R.trajectory_obs]
    rfl)

theorem realize_causal [MeasurableEq S] [Nonempty A] [StandardBorelSpace A]
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    {Q : Measure (R.Tape (S × A))} (hQ : R.Fresh Q) (he : R.evolves step Q) :
    ∃ π : Rule randomSeed S A R.Vec, R.randomRecord step (R.initialLaw Q) π = Q := by
  have := hQ.1
  have hp : IsProbabilityMeasure (R.initialLaw Q) := by
    unfold initialLaw
    infer_instance
  obtain ⟨K,hK,hc⟩ := R.conditional_actions (Q := Q)
  choose F hf hm using fun t => (K t).exists_measurable_map_eq_unitInterval
  exact ⟨R.sampleRule F hf, R.causal_unique hs (R.random_fresh hs _ _) hQ
    (R.random_evolves hs _ _) he (R.random_initial hs _ _) (R.random_samples hs _ hf hK hm) hc⟩

end OWMR.Retail
