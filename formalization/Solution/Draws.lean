module

public import Solution.InitialFresh

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

abbrev randomSeed : Seed where
  Ω := ℕ → I
  law := Measure.infinitePi fun _ => volume

theorem draw_prefix (t : ℕ) :
    MeasurePreserving (fun v : ℕ → I => ((fun i : Fin t => v i.val),v t)) randomSeed.law
      ((Measure.pi fun _ : Fin t => (volume : Measure I)).prod volume) :=
  ((MeasurePreserving.id _).prod (measurePreserving_eval_infinitePi _ 0)).comp
    (split_iid (volume : Measure I) t)

theorem swap_inputs {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) [SFinite μ] [SFinite ν] :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap,Measure.prod_swap⟩

theorem factor_draw {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) [SFinite μ] [SFinite ν] (t : ℕ) :
    MeasurePreserving (fun w : X × (ℕ → I) × Y => ((w.1,w.2.2,
      fun i : Fin t => w.2.1 i.val),w.2.1 t)) (μ.prod (randomSeed.law.prod ν))
      ((μ.prod (ν.prod (Measure.pi fun _ : Fin t => (volume : Measure I)))).prod volume) := by
  have h := (measurePreserving_prodAssoc _ _ _).symm.comp (((MeasurePreserving.id ν).prod
    (draw_prefix t)).comp (swap_inputs randomSeed.law ν))
  have h' := (measurePreserving_prodAssoc _ _ _).symm.comp ((MeasurePreserving.id μ).prod h)
  exact h'

theorem sample_joint {X A : Type} [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure X} [SFinite μ] {K : Kernel X A} [IsMarkovKernel K]
    {F : X → I → A} (hf : Measurable (Function.uncurry F))
    (he : ∀ x, volume.map (F x) = K x) :
    MeasurePreserving (fun p : X × I => (p.1,F p.1 p.2)) (μ.prod volume) (μ.compProd K) := by
  have hm : Measurable (fun p : X × I => (p.1,F p.1 p.2)) := measurable_fst.prodMk hf
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm),Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  have hx : Measurable (F x) := hf.comp (measurable_const.prodMk measurable_id)
  rw [← he x,Measure.map_apply hx (hs.preimage (by fun_prop))]
  rfl

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {step : S → A → R.Vec → S} {ν : Measure S}

def sampleRule (F : ∀ t, R.Obs S A t → I → A) (hf : ∀ t, Measurable (Function.uncurry (F t))) :
    Rule randomSeed S A R.Vec :=
  ⟨fun t w => F t (R.toObs w.2) (w.1 t),fun t =>
    (hf t).comp (((R.measurable_toObs t).comp measurable_snd).prodMk
      ((measurable_pi_apply t).comp measurable_fst))⟩

def drawInputs {t : ℕ} (x : S × (ℕ → R.Vec) × (Fin t → I)) : R.Inputs S randomSeed :=
  (x.1,(fun j => if hj : j < t then x.2.2 ⟨j,hj⟩ else 0),x.2.1)

theorem measurable_drawInputs (t : ℕ) :
    Measurable (R.drawInputs (S := S) (t := t)) := by
  refine measurable_fst.prodMk (Measurable.prodMk (Measurable.of_eval fun j => ?_)
    measurable_snd.fst)
  split_ifs <;> fun_prop

end OWMR.Retail
