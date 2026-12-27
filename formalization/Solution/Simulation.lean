module

public import Solution.Implement

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {ξ : R.Stock L} {π : R.Policy L z} {S : Set ℝ}

theorem transformed_feasible (h : ℝ) (hξ : R.Valid ξ) (hπ : R.Admissible S ξ π) :
    ∀ᵐ ω ∂R.experiment z, ∀ t,
      R.PhysicalState (R.transformed h ξ π ω t).1 ∧
      R.Capped (R.transformed h ξ π ω t).1 (R.transformed h ξ π ω t).2 := by
  filter_upwards [hπ] with ω hω
  exact fun t => ⟨R.physical_project h (R.run_valid hξ π (fun k => (hω k).1) t),
    R.capped_encode h (hω t).1⟩

theorem admissible_transformed (h : ℝ)
    (hπ : ∀ᵐ ω ∂R.experiment z, ∀ t,
      let sa := R.transformed h ξ π ω t
      R.Capped sa.1 sa.2 ∧ (0 < R.order sa.1 sa.2 → R.U h - sa.2.2 ∈ S)) :
    R.Admissible S ξ π := by
  filter_upwards [hπ] with ω hω
  intro t
  have hc := (R.feasible_decode h (R.run ξ π ω t).1 _).mpr (hω t).1
  have ht := (hω t).2
  simp only [transformed,R.decode_encode,R.order_encode,R.encode_back,sub_sub_cancel] at hc ht
  exact ⟨hc,ht⟩

theorem equal_totals (h : ℝ) {ρ : R.Plan L z}
    (he : ∀ ω, R.transformed h ξ π ω = R.path (R.project h ξ) ρ ω) :
    R.M h ξ π = R.planTotal h (R.project h ξ) ρ := by
  funext T
  apply lintegral_congr
  intro ω
  rw [← he]
  exact Finset.sum_congr rfl fun t _ => congrArg ENNReal.ofReal (R.shifted_cost h _ _)

theorem simulate (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) :
    ∃ ρ : R.Plan L z, ∀ ω, R.path (R.project h ξ) ρ ω = R.transformed h ξ π ω :=
  R.implement_pairs R.nextState (R.project h ξ) (R.transformed h ξ π)
    (fun t => (R.transformed_adapted h ξ π t).snd) (R.transformed_zero h ξ π)
    (R.transformed_step h ξ π)

theorem implement_transformed (h : ℝ) (ξ : R.Stock L)
    (f : z.Ω × (ℕ → R.Vec) → ℕ → R.Pair L)
    (hf : ∀ t, Measurable[R.info z t] (fun ω => f ω t))
    (h0 : ∀ ω, (f ω 0).1 = R.project h ξ)
    (hs : ∀ ω t, (f ω (t+1)).1 = R.nextState (f ω t).1 (f ω t).2 (ω.2 t)) :
    ∃ π : R.Policy L z, ∀ ω, R.transformed h ξ π ω = f ω := by
  obtain ⟨π,hπ⟩ := R.implement R.step (fun ω t => R.decode (f ω t).1 (f ω t).2)
    (fun t => R.cont_decode.measurable.comp (hf t))
  refine ⟨π, fun ω => funext fun t => ?_⟩
  have hstate (k) (hk : (R.transformed h ξ π ω k).1 = (f ω k).1) :
      R.transformed h ξ π ω k = f ω k := by
    refine Prod.ext hk ?_
    change R.project h (R.run ξ π ω k).1 = _ at hk
    change R.encode h (R.run ξ π ω k).1 (play R.step ξ π ω k).2 = _
    rw [hπ,← hk,R.encode_decode]
  induction t with
  | zero => exact hstate 0 (h0 ω).symm
  | succ t ih =>
    apply hstate
    rw [R.transformed_step,ih,hs]

theorem lift_plan (h : ℝ) (ξ : R.Stock L) (ρ : R.Plan L z) :
    ∃ π : R.Policy L z, ∀ ω, R.transformed h ξ π ω = R.path (R.project h ξ) ρ ω :=
  R.implement_transformed h ξ _ (R.path_adapted (R.project h ξ) ρ)
    (R.path_zero _ _) (R.path_step _ _)

theorem simulation_proof : R.simulationGoal := by
  intro L h _ ξ hξ z targets
  constructor
  · intro π hπ
    obtain ⟨ρ,he⟩ := R.simulate h ξ π
    refine ⟨R.transformed_fresh h ξ π,ρ,?_,he,(R.equal_totals h (fun ω => (he ω).symm)).symm⟩
    filter_upwards [R.transformed_feasible h hξ hπ] with ω hω
    rwa [he]
  · intro ρ hρ ht
    obtain ⟨π,he⟩ := R.lift_plan h ξ ρ
    refine ⟨π,R.admissible_transformed h ?_,he,R.equal_totals h he⟩
    filter_upwards [hρ,ht] with ω hω hω'
    rw [he]
    exact fun t => ⟨(hω t).2,hω' t⟩

end OWMR.Retail
