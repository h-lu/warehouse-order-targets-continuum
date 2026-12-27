module

public import Solution.SampleRule

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

open scoped Classical

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {z : Seed} {L : ℕ+} {B : Set ℝ}

theorem repair_rule (step : S → A → R.Vec → S) (π : Rule z S A R.Vec)
    {valid : S → Prop} {good : S × A → Prop} (hg : MeasurableSet {q | good q})
    {f : S → A} (hf : Measurable f) (he : ∀ s, valid s → good (s,f s)) :
    ∃ ρ : Rule z S A R.Vec, (∀ t u H, valid H.1 → good (H.1,ρ.choose t (u,H))) ∧
      ∀ s ω, (∀ t, good (play step s π ω t)) → play step s ρ ω = play step s π ω := by
  let ρ : Rule z S A R.Vec :=
    ⟨fun t x => if good (x.2.1,π.choose t x) then π.choose t x else f x.2.1, fun t =>
      Measurable.ite (hg.preimage (measurable_snd.fst.prodMk (π.measurable t))) (π.measurable t)
        (hf.comp measurable_snd.fst)⟩
  refine ⟨ρ,fun t u H h => ?_,fun s ω h => ?_⟩
  · dsimp only [ρ]
    split_ifs with ha
    · exact ha
    · exact he _ h
  have hρ (t) : ρ.choose t (ω.1,history step s π ω t) = π.choose t (ω.1,history step s π ω t) :=
    ite_eq_left (h t)
  have hh (t : ℕ) : history step s ρ ω t = history step s π ω t := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [history,ih,hρ]
  exact funext fun t => by simp only [play,hh,hρ]

def accepted (B : Set ℝ) (q : R.Stock L × R.Flow) : Prop :=
  R.Feasible q.1 q.2 ∧ (0 < q.2.1 → R.E q.1 + q.2.1 ∈ B)

theorem measurable_accepted (hB : MeasurableSet B) (L : ℕ+) :
    MeasurableSet {q : R.Stock L × R.Flow | R.accepted B q} :=
  (R.closed_feasible L).measurableSet.inter
    ((measurableSet_lt measurable_const measurable_snd.fst).imp
      (hB.preimage ((R.cont_E.measurable.comp measurable_fst).add measurable_snd.fst)))

theorem repair_policy (hB : MeasurableSet B) {ξ : R.Stock L} {π : R.Policy L z}
    (hπ : R.Admissible B ξ π) :
    ∃ ρ : R.Policy L z, R.Safe B ρ ∧ ∀ᵐ ω ∂R.experiment z, R.run ξ ρ ω = R.run ξ π ω := by
  obtain ⟨ρ,hρ,he⟩ := R.repair_rule R.step π (valid := R.Valid) (good := R.accepted B)
    (R.measurable_accepted hB L) (f := fun _ => 0) measurable_const
    (fun _ h => ⟨R.feasible_zero h,fun hn => ((lt_irrefl 0) hn).elim⟩)
  exact ⟨ρ,hρ,hπ.mono fun ω hω => he ξ ω hω⟩

theorem record_congr {ξ : R.Stock L} {π ρ : R.Policy L z}
    (h : ∀ᵐ ω ∂R.experiment z, R.run ξ ρ ω = R.run ξ π ω) : R.record ξ ρ = R.record ξ π :=
  Measure.map_congr (h.mono fun _ he => by simp only [he])

theorem causal_record (hB : MeasurableSet B) {ξ : R.Stock L} {π : R.Policy L z}
    (hπ : R.Admissible B ξ π) : R.CausalPhysical B ξ (R.record ξ π) := by
  refine ⟨R.record_fresh ξ π,?_⟩
  have hm := R.record_map (f := R.run ξ π) (R.run_adapted ξ π)
  refine (ae_map_iff hm.aemeasurable ?_).mpr (hπ.mono fun ω hω =>
    ⟨rfl,fun t => ⟨(hω t).1,(hω t).2,R.run_step ξ π ω t⟩⟩)
  rw [ofPred_and,ofPred_forall]
  refine (measurableSet_eq_fun (measurable_pi_apply _).fst.fst measurable_const).inter
    (MeasurableSet.iInter fun t => ?_)
  simp only [← and_assoc]
  exact ((R.measurable_accepted hB L).preimage (measurable_pi_apply t).fst).inter
    (measurableSet_eq_fun (measurable_pi_apply (t+1)).fst.fst
      (R.cont_step.measurable.comp (measurable_pi_apply t)))

end OWMR.Retail
