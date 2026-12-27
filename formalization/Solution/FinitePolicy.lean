module

public import Solution.Present

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {s : R.State L} {h β : ℝ}

theorem finite_policy (hh : h ∈ R.rates) (hβ : 0 ≤ β) (T : ℕ) (z : Seed) (hs : R.Reduced s) :
    ∃ π : R.Plan L z, R.Follows R.Reduced R.CompactChoice s π ∧
      R.partialCost h β s π T = ENNReal.ofReal (R.iter h β T s) := by
  choose f hm he using R.iter_policy L h β
  obtain ⟨π,hπ⟩ := R.feedback_plan (F := fun t => f (T-(t+1))) (fun t => hm _) z
  have hf := R.follows_feedback (F := fun t => f (T-(t+1))) hs
    (fun _ _ h => (he _ _ h).1.1) (Eventually.of_forall (hπ s))
  refine ⟨π, hf.mono fun ω hω t => ⟨(hω t).1,?_⟩,?_⟩
  · rw [hπ]
    exact (he _ _ (hω t).1).1
  · have hl (t n : ℕ) (ht : t+n = T) :
        ENNReal.ofReal (R.iter h β T s) = R.present h β s π t (R.iter h β n) := by
      induction t generalizing n with
      | zero => simp [← ht]
      | succ t ih =>
        refine (ih (n+1) (by omega)).trans (R.present_eq (R.iter_test hh hβ n)
          hh hβ hf t (hf.mono fun ω hω => ?_))
        rw [hπ,show T-(t+1) = n by omega]
        exact (he n _ (hω t).1).2
    simpa [present,iter] using (hl T 0 rfl).symm

theorem iter_finite (L : ℕ+) (hh : h ∈ R.rates) (hβ : 0 ≤ β) :
    R.FiniteValues (L := L) h β (R.iter h β) := by
  intro T
  refine ⟨R.iter_cont _ _ _,fun s hs =>
    ⟨R.iter_nonneg hh hβ T hs,rfl,fun _ _ hπ => R.iter_lower hh hβ hπ T,
      ⟨trivialSeed,R.finite_policy hh hβ T _ hs⟩,(R.iter_stage hh hβ T).le s hs,
      (R.iter_spec h β T hs).2⟩⟩

theorem finiteValue_proof : R.finiteValueGoal := by
  intro L h hh β hβ
  exact ⟨fun _ => R.choice_compact, R.iter h β,R.iter_finite L hh (by linarith [hβ.1])⟩

end OWMR.Retail
