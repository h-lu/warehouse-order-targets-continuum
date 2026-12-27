module

public import Solution.Ensemble

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

theorem split_head {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : ℕ → X => (w 0,fun j => w (1+j)))
      (Measure.infinitePi fun _ => μ) (μ.prod (Measure.infinitePi fun _ : ℕ => μ)) :=
  ((measurePreserving_eval (fun _ : Fin 1 => μ) 0).prod (MeasurePreserving.id _)).comp
    (split_iid μ 1)

theorem swap_middle {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : X × Y × Z => (x.2.1,x.1,x.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    (((swap_inputs μ ν).prod (MeasurePreserving.id ρ)).comp
      (measurePreserving_prodAssoc μ ν ρ).symm)

theorem swap_pairs {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] (μ : Measure X) (ν : Measure Y)
    (ρ : Measure Z) (τ : Measure W) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun x : (X × Y) × (Z × W) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((μ.prod ν).prod (ρ.prod τ)) ((μ.prod ρ).prod (ν.prod τ)) :=
  (measurePreserving_prodAssoc μ ρ (ν.prod τ)).symm.comp
    (((MeasurePreserving.id μ).prod (swap_middle ν ρ τ)).comp
      (measurePreserving_prodAssoc μ ν (ρ.prod τ)))

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {L : ℕ+} {μ : Measure (R.Pair L)} {K : Kernel (R.State L) R.Action}
  {F : R.State L → I → R.Action}

theorem experiment_head :
    MeasurePreserving (fun w : randomSeed.Ω × (ℕ → R.Vec) =>
      ((w.1 0,w.2 0),((fun j => w.1 (1+j)),(fun j => w.2 (1+j)))))
      (R.experiment randomSeed) (((volume : Measure I).prod R.day).prod (R.experiment randomSeed)) :=
  (swap_pairs _ _ _ _).comp ((split_head (volume : Measure I)).prod (split_head R.day))

local instance random_experiment_prob : IsProbabilityMeasure (R.experiment randomSeed) := by
  unfold experiment
  infer_instance

theorem inputs_head (ν : Measure S) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : R.Inputs S randomSeed =>
      (((w.1,w.2.1 0),w.2.2 0),((fun j => w.2.1 (1+j)),(fun j => w.2.2 (1+j)))))
      (ν.prod (R.experiment randomSeed))
      (((ν.prod (volume : Measure I)).prod R.day).prod (R.experiment randomSeed)) := by
  have h := (measurePreserving_prodAssoc _ _ _).symm.comp
    ((MeasurePreserving.id ν).prod R.experiment_head)
  exact ((measurePreserving_prodAssoc _ _ _).symm.prod (MeasurePreserving.id _)).comp h

def updateInputs (F : R.State L → I → R.Action) (w : R.Inputs (R.State L) randomSeed) :
    R.Inputs (R.State L) randomSeed :=
  (R.nextState w.1 (F w.1 (w.2.1 0)) (w.2.2 0), fun j => w.2.1 (1+j), fun j => w.2.2 (1+j))

theorem update_law (hi : R.Invariant μ) [IsMarkovKernel K] (hK : μ.fst.compProd K = μ)
    (hf : Measurable (Function.uncurry F)) (he : ∀ s, volume.map (F s) = K s) :
    MeasurePreserving (R.updateInputs F) (μ.fst.prod (R.experiment randomSeed))
      (μ.fst.prod (R.experiment randomSeed)) := by
  have := hi.1
  have ha := sample_joint (μ := μ.fst) hf he
  rw [hK] at ha
  have hb : MeasurePreserving (fun p : R.Pair L × R.Vec => R.nextState p.1.1 p.1.2 p.2)
      (μ.prod R.day) μ.fst := ⟨R.cont_nextState.measurable,hi.2.2⟩
  exact ((hb.comp (ha.prod (MeasurePreserving.id R.day))).prod
    (MeasurePreserving.id _)).comp (R.inputs_head μ.fst)

end OWMR.Retail
