module

public import Solution.Observation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

theorem joint_image {X Y U V : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] {μ : Measure X} {ν : Measure V} [IsFiniteMeasure μ] [SFinite ν]
    {g : X → Y} {d : X → V} {f : Y → U}
    (h : MeasurePreserving (fun x => (g x,d x)) μ ((μ.map g).prod ν))
    (hf : Measurable f) :
    MeasurePreserving (fun x => (f (g x),d x)) μ ((μ.map (fun x => f (g x))).prod ν) := by
  have h' : MeasurePreserving f (μ.map g) (μ.map (fun x => f (g x))) :=
    ⟨hf,Measure.map_map hf h.measurable.fst⟩
  exact (h'.prod (MeasurePreserving.id ν)).comp h

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {step : S → A → R.Vec → S} {Q Q' : Measure (R.Tape (S × A))}

theorem chosen_day (hQ : R.Fresh Q) (t : ℕ) :
    MeasurePreserving (fun u => (R.chosen t u,(u t).2)) Q
      ((Q.map (R.chosen t)).prod R.day) := by
  have := hQ.1
  exact joint_image (g := R.seen t) (f := fun y => ((y.1,y.2.1),y.2.2))
    (R.fresh_day hQ t) (measurable_fst.prodMk measurable_snd.fst |>.prodMk measurable_snd.snd)

theorem obs_advance (hQ : R.Fresh Q)
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (he : R.evolves step Q) (t : ℕ) :
    Q.map (R.obs (t+1)) = ((Q.map (R.chosen t)).prod R.day).map (R.addObs step t) := by
  rw [← (R.chosen_day hQ t).map_eq,Measure.map_map (R.measurable_addObs hs t)
    (R.chosen_day hQ t).measurable]
  exact Measure.map_congr (he.mono fun _ hu => R.obs_step t (hu t))

theorem causal_unique (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (hQ : R.Fresh Q) (hQ' : R.Fresh Q') (he : R.evolves step Q) (he' : R.evolves step Q')
    (h0 : R.initialLaw Q = R.initialLaw Q') {K : ∀ t, Kernel (R.Obs S A t) A}
    (hK : R.Samples Q K) (hK' : R.Samples Q' K) : Q = Q' := by
  have := hQ.1
  apply R.obs_ext
  intro t
  induction t with
  | zero => rw [R.obs_start,R.obs_start,h0]
  | succ t ih => rw [R.obs_advance hQ hs he,R.obs_advance hQ' hs he',hK,hK',ih]

theorem conditional_actions [Nonempty A] [StandardBorelSpace A] [IsFiniteMeasure Q] :
    ∃ K : ∀ t, Kernel (R.Obs S A t) A, (∀ t, IsMarkovKernel (K t)) ∧ R.Samples Q K := by
  refine ⟨fun t => (Q.map (R.chosen t)).condKernel,fun t => inferInstance,fun t => ?_⟩
  have he := (Q.map (R.chosen t)).disintegrate (Q.map (R.chosen t)).condKernel
  have hf : (Q.map (R.chosen t)).fst = Q.map (R.obs t) :=
    Measure.fst_map_prodMk (R.measurable_obs t) (measurable_pi_apply t).fst.snd
  rw [hf] at he
  exact he.symm

end OWMR.Retail
