module

public import Solution.Information

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {z : Seed} {S A : Type} [MeasurableSpace S] [MeasurableSpace A]

def pastInputs (t : ℕ) (u : z.Ω × History S A R.Vec t) : z.Ω × (Fin t → R.Vec) :=
  (u.1, fun i => (u.2.2 i).2.2)

@[fun_prop] theorem measurable_pastInputs (t : ℕ) :
    Measurable (R.pastInputs (z := z) (S := S) (A := A) t) := by
  unfold pastInputs
  fun_prop

theorem history_past (step : S → A → R.Vec → S) (s : S) (π : Rule z S A R.Vec)
    (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) (i : Fin t) :
    (history step s π ω t).2 i =
      ((play step s π ω i.val).1, (play step s π ω i.val).2, ω.2 i.val) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [history]
      simp only [Fin.snoc_last]
      rfl
    | cast j =>
      rw [history]
      simp only [Fin.snoc_castSucc]
      exact ih j

theorem pastInputs_history (step : S → A → R.Vec → S) (s : S) (π : Rule z S A R.Vec)
    (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    R.pastInputs (z := z) t (ω.1, history step s π ω t) = R.prior z t ω := by
  exact Prod.ext rfl (funext fun i => congrArg (fun v : S × A × R.Vec => v.2.2)
    (R.history_past step s π ω t i))

/-- A sequence adapted to the exogenous inputs can be implemented using the
actual observations. The state is allowed to differ from that of a simulated plan. -/
theorem implement [Nonempty A] [StandardBorelSpace A] (step : S → A → R.Vec → S)
    (f : z.Ω × (ℕ → R.Vec) → ℕ → A)
    (hf : ∀ t, Measurable[R.info z t] (fun ω => f ω t)) :
    ∃ π : Rule z S A R.Vec, ∀ (s : S) (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ),
      (play step s π ω t).2 = f ω t := by
  choose g hg he using fun t => (hf t).exists_eq_measurable_comp
  let π : Rule z S A R.Vec :=
    ⟨fun t => g t ∘ R.pastInputs (z := z) t, fun t => (hg t).comp (R.measurable_pastInputs t)⟩
  refine ⟨π, fun s ω t => ?_⟩
  change g t (R.pastInputs (z := z) t (ω.1,history step s π ω t)) = f ω t
  rw [R.pastInputs_history]
  exact (congrFun (he t) ω).symm

theorem implement_pairs [Nonempty A] [StandardBorelSpace A] (step : S → A → R.Vec → S)
    (s : S) (f : z.Ω × (ℕ → R.Vec) → ℕ → S × A)
    (hf : ∀ t, Measurable[R.info z t] (fun ω => (f ω t).2))
    (h0 : ∀ ω, (f ω 0).1 = s)
    (hs : ∀ ω t, (f ω (t+1)).1 = step (f ω t).1 (f ω t).2 (ω.2 t)) :
    ∃ π : Rule z S A R.Vec, ∀ ω, play step s π ω = f ω := by
  obtain ⟨π,hπ⟩ := R.implement step (fun ω t => (f ω t).2) hf
  refine ⟨π, fun ω => funext fun t => ?_⟩
  induction t with
  | zero => exact Prod.ext (h0 ω).symm (hπ s ω 0)
  | succ t ih =>
    refine Prod.ext ?_ (hπ s ω (t+1))
    change step (play step s π ω t).1 (play step s π ω t).2 (ω.2 t) = _
    rw [ih,hs]

variable {L : ℕ+}

theorem transformed_zero (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z)
    (ω : z.Ω × (ℕ → R.Vec)) :
    (R.transformed h ξ π ω 0).1 = R.project h ξ := rfl

theorem transformed_step (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z)
    (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.transformed h ξ π ω (t+1)).1 =
      R.nextState (R.transformed h ξ π ω t).1 (R.transformed h ξ π ω t).2 (ω.2 t) :=
  R.project_step h _ _ _

theorem path_zero (s : R.State L) (π : R.Plan L z) (ω : z.Ω × (ℕ → R.Vec)) :
    (R.path s π ω 0).1 = s := rfl

theorem path_step (s : R.State L) (π : R.Plan L z) (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.path s π ω (t+1)).1 = R.nextState (R.path s π ω t).1 (R.path s π ω t).2 (ω.2 t) := rfl

end OWMR.Retail
