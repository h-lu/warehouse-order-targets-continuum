module

public import Solution.ShiftInputs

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

local instance draw_prob : IsProbabilityMeasure (R.experiment randomSeed) :=
  R.experiment_prob randomSeed

def markovRule (F : R.State L → I → R.Action) (hf : Measurable (Function.uncurry F)) :
    R.Plan L randomSeed :=
  R.sampleRule (fun _ x u => F x.2 u)
    (fun _ => hf.comp (measurable_fst.snd.prodMk measurable_snd))

theorem markov_action (hf : Measurable (Function.uncurry F))
    (w : R.Inputs (R.State L) randomSeed) (t : ℕ) :
    (R.path w.1 (R.markovRule F hf) w.2 t).2 =
      F (R.path w.1 (R.markovRule F hf) w.2 t).1 (w.2.1 t) := rfl

theorem time_shift (hf : Measurable (Function.uncurry F))
    (w : R.Inputs (R.State L) randomSeed) (t : ℕ) :
    R.path w.1 (R.markovRule F hf) w.2 (1+t) =
      R.path (R.updateInputs F w).1 (R.markovRule F hf) (R.updateInputs F w).2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc]
    have hs : (R.path w.1 (R.markovRule F hf) w.2 (1+t+1)).1 =
        (R.path (R.updateInputs F w).1 (R.markovRule F hf) (R.updateInputs F w).2 (t+1)).1 := by
      rw [R.path_step,R.path_step,ih]
      rfl
    exact Prod.ext hs (by rw [R.markov_action hf w,R.markov_action hf (R.updateInputs F w),hs]; rfl)

theorem time_invariant (hi : R.Invariant μ) [IsMarkovKernel K] (hK : μ.fst.compProd K = μ)
    (hf : Measurable (Function.uncurry F)) (he : ∀ s, volume.map (F s) = K s) (t : ℕ) :
    let Q := R.ensemble μ.fst (R.markovRule F hf)
    Q.map (fun u j => u (t+j)) = Q := by
  let π := R.markovRule F hf
  let f := R.trajectory R.nextState π
  let m := μ.fst.prod (R.experiment randomSeed)
  have hm : Measurable f := R.measurable_trajectory (step := R.nextState) R.cont_nextState.measurable π
  have hu : MeasurePreserving (R.updateInputs F) m m := R.update_law hi hK hf he
  let shift := fun k : ℕ => fun u : R.Process L => fun j : ℕ => u (k+j)
  have hs (k : ℕ) : Measurable (shift k) := by unfold shift; fun_prop
  have h1 : (m.map f).map (shift 1) = m.map f := by
    rw [Measure.map_map (hs _) hm]
    have h : shift 1 ∘ f = f ∘ R.updateInputs F :=
      funext fun w => funext fun j => Prod.ext (R.time_shift hf w j) rfl
    rw [h,← Measure.map_map hm hu.measurable,hu.map_eq]
  change (m.map f).map (shift t) = m.map f
  induction t with
  | zero => simp [shift]
  | succ t ih =>
    have h : shift (t+1) = shift 1 ∘ shift t := by
      funext u j
      simp only [shift,Function.comp_apply,Nat.add_assoc]
    rw [h,← Measure.map_map (hs _) (hs _),ih,h1]

theorem initial_pair (hi : R.Invariant μ) [IsMarkovKernel K] (hK : μ.fst.compProd K = μ)
    (hf : Measurable (Function.uncurry F)) (he : ∀ s, volume.map (F s) = K s) :
    R.marginal (R.ensemble μ.fst (R.markovRule F hf)) 0 = μ := by
  have := hi.1
  have hm := R.measurable_trajectory (step := R.nextState) R.cont_nextState.measurable
    (R.markovRule F hf)
  have ha := sample_joint (μ := μ.fst) hf he
  rw [hK] at ha
  have hb : MeasurePreserving (fun x : randomSeed.Ω × (ℕ → R.Vec) => x.1 0)
      (R.experiment randomSeed) volume :=
    (measurePreserving_eval_infinitePi (fun _ => (volume : Measure I)) 0).comp measurePreserving_fst
  change ((μ.fst.prod (R.experiment randomSeed)).map (R.trajectory R.nextState
    (R.markovRule F hf))).map (fun u => (u 0).1) = μ
  rw [Measure.map_map (by fun_prop) hm]
  exact (ha.comp ((MeasurePreserving.id _).prod hb)).map_eq

end OWMR.Retail
