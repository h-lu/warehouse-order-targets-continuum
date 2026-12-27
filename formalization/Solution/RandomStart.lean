module

public import Solution.CausalLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {step : S → A → R.Vec → S} {z z' : Seed} {ν : Measure S}

abbrev Inputs (S : Type) (z : Seed) := S × z.Ω × (ℕ → R.Vec)

def trajectory (step : S → A → R.Vec → S) (π : Rule z S A R.Vec) (w : R.Inputs S z) :
    R.Tape (S × A) := fun t => (play step w.1 π w.2 t,w.2.2 t)

def randomRecord (step : S → A → R.Vec → S) (ν : Measure S) (π : Rule z S A R.Vec) :=
  (ν.prod (R.experiment z)).map (R.trajectory step π)

theorem history_congr {s : S} {π : Rule z S A R.Vec} {ρ : Rule z' S A R.Vec}
    {w : z.Ω × (ℕ → R.Vec)} {v : z'.Ω × (ℕ → R.Vec)} {t : ℕ}
    (hπ : ∀ j < t, ∀ H, π.choose j (w.1,H) = ρ.choose j (v.1,H))
    (hd : ∀ j < t, w.2 j = v.2 j) :
    history step s π w t = history step s ρ v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht := Nat.lt_succ_self t
    simp only [history,ih (fun j h => hπ j (h.trans ht)) (fun j h => hd j (h.trans ht)),
      hπ t ht,hd t ht]

theorem trajectory_obs (step : S → A → R.Vec → S) (π : Rule z S A R.Vec)
    (w : R.Inputs S z) (t : ℕ) :
    R.obs t (R.trajectory step π w) = R.toObs (history step w.1 π w.2 t) := by
  refine Prod.ext (funext fun j => ?_) rfl
  unfold obs toObs
  dsimp only
  rw [R.history_past]
  rfl

theorem measurable_history
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (π : Rule z S A R.Vec) (t : ℕ) :
    Measurable (fun w : R.Inputs S z => history step w.1 π w.2 t) := by
  induction t with
  | zero => exact measurable_fst.prodMk measurable_const
  | succ t ih =>
    have ha := (π.measurable t).comp (measurable_snd.fst.prodMk ih)
    have hd : Measurable (fun w : R.Inputs S z => w.2.2 t) := by fun_prop
    exact (hs.comp ((ih.fst.prodMk ha).prodMk hd)).prodMk
      (measurable_snoc ih.snd (ih.fst.prodMk (ha.prodMk hd)))

theorem measurable_trajectory
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (π : Rule z S A R.Vec) : Measurable (R.trajectory step π) := by
  refine Measurable.of_eval fun t => ?_
  have hm := R.measurable_history hs π t
  exact (hm.fst.prodMk ((π.measurable t).comp (measurable_snd.fst.prodMk hm))).prodMk
    ((measurable_pi_apply t).comp measurable_snd.snd)

theorem random_evolves [MeasurableEq S]
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (ν : Measure S) (π : Rule z S A R.Vec) :
    R.evolves step (R.randomRecord step ν π) := by
  unfold evolves
  rw [ae_all_iff]
  intro t
  apply (ae_map_iff (R.measurable_trajectory hs π).aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply (t+1)).fst.fst
      (hs.comp (measurable_pi_apply t)))).mpr
  exact Eventually.of_forall fun _ => rfl

theorem random_initial
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (ν : Measure S) (π : Rule z S A R.Vec) :
    R.initialLaw (R.randomRecord step ν π) = ν := by
  rw [initialLaw,randomRecord,Measure.map_map (by fun_prop) (R.measurable_trajectory hs π)]
  exact measurePreserving_fst.map_eq

theorem record_initial
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2))
    (s : S) (π : Rule z S A R.Vec) :
    R.randomRecord step (Measure.dirac s) π =
      (R.experiment z).map fun ω t => (play step s π ω t,ω.2 t) := by
  rw [randomRecord,Measure.dirac_prod,Measure.map_map (R.measurable_trajectory hs π)
    (by fun_prop)]
  rfl

end OWMR.Retail
