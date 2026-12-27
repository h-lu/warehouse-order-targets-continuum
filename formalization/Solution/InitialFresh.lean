module

public import Solution.RandomStart

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

theorem joint_factor {X Y U V : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] {μ : Measure X} {ρ : Measure Y}
    {ν : Measure V} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {g : X → Y} {d : X → V} {f : Y → U}
    (h : MeasurePreserving (fun x => (g x,d x)) μ (ρ.prod ν)) (hf : Measurable f) :
    MeasurePreserving (fun x => (f (g x),d x)) μ ((μ.map (fun x => f (g x))).prod ν) := by
  have hp : μ.map g = ρ := (measurePreserving_fst.comp h).map_eq
  exact joint_image (g := g) (d := d) (f := f) (by rw [hp]; exact h) hf

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {step : S → A → R.Vec → S} {z : Seed} {ν : Measure S}

theorem prior_joint (ν : Measure S) [IsProbabilityMeasure ν] (z : Seed) (t : ℕ) :
    MeasurePreserving (fun w : R.Inputs S z => ((w.1,R.prior z t w.2),R.future z t w.2))
      (ν.prod (R.experiment z)) ((ν.prod (z.law.prod (R.words t))).prod R.stream) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp
    ((MeasurePreserving.id ν).prod (R.prior_future z t))

def completeInput (z : Seed) {t : ℕ} (a : S × z.Ω × (Fin t → R.Vec)) : R.Inputs S z :=
  (a.1,a.2.1,fun j => if hj : j < t then a.2.2 ⟨j,hj⟩ else 0)

theorem measurable_completeInput (z : Seed) (t : ℕ) :
    Measurable (R.completeInput (S := S) (t := t) z) := by
  refine measurable_fst.prodMk (measurable_snd.fst.prodMk (Measurable.of_eval fun j => ?_))
  split_ifs <;> fun_prop

theorem completed_seen (step : S → A → R.Vec → S) (π : Rule z S A R.Vec)
    (t : ℕ) (w : R.Inputs S z) :
    R.seen t (R.trajectory step π (R.completeInput z (w.1,R.prior z t w.2))) =
      R.seen t (R.trajectory step π w) := by
  let v := R.completeInput z (w.1,R.prior z t w.2)
  have hh : history step v.1 π v.2 t = history step w.1 π w.2 t :=
    R.history_congr (fun j _ _ => rfl) (fun j hj => by simp [v,completeInput,prior,hj])
  have he : R.obs t (R.trajectory step π v) = R.obs t (R.trajectory step π w) := by
    rw [R.trajectory_obs,R.trajectory_obs,hh]
  have hfst := congrArg Prod.fst he
  refine Prod.ext hfst ?_
  change play step v.1 π v.2 t = play step w.1 π w.2 t
  rw [play,play,hh]
  rfl

theorem random_fresh
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (ν : Measure S) [IsProbabilityMeasure ν] (π : Rule z S A R.Vec) :
    R.Fresh (R.randomRecord step ν π) := by
  have hm := R.measurable_trajectory hs π
  refine ⟨by unfold randomRecord; infer_instance,fun t => ?_⟩
  let f := fun a : S × z.Ω × (Fin t → R.Vec) => R.seen t (R.trajectory step π (R.completeInput z a))
  have hf : Measurable f := (R.measurable_seen t).comp (hm.comp (R.measurable_completeInput z t))
  have h := R.prior_joint ν z t
  have hi := joint_factor h hf
  rw [randomRecord,Measure.map_map ((R.measurable_seen t).prodMk (by fun_prop)) hm,
    Measure.map_map (R.measurable_seen t) hm]
  have he' := hi.map_eq
  simp only [f,R.completed_seen] at he'
  exact he'

end OWMR.Retail
