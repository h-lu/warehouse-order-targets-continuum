module

public import Solution.Waiting

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h a : ℝ} {ξ : R.Stock L}

theorem fit_average (hh : h ∈ R.rates) (ha : a ≤ R.edge L) (hξ : R.Valid ξ)
    {τ : z.Ω × (ℕ → R.Vec) → ℕ} (hτ : R.EntryDate z τ)
    (he : ∀ᵐ ω ∂R.experiment z, ∀ t, τ ω ≤ t ↔
      0 ≤ (R.transformed h ξ (R.fitRule h a) ω t).1.1 ∧
        (R.transformed h ξ (R.fitRule h a) ω t).2.2 = a) :
    upperAverage (R.N h ξ (R.fitRule (z := z) h a)) = ENNReal.ofReal (R.receipt L h a) := by
  let π : R.Policy L z := R.fitRule h a
  let u := R.transformed h ξ π
  let f := fun t ω => R.shifted h (R.run ξ π ω t).1 (R.run ξ π ω t).2
  have hπ : R.Admissible univ ξ π := R.admissible_univ (R.safe_admissible hξ (R.fit_safe hh a))
  have hN := ((R.sandwich_proof L h hh ξ hξ).2 z π hπ).2.2
  refine Eq.trans hN.symm ?_
  have hm (t : ℕ) : Measurable (f t) :=
    (R.cont_shifted h).measurable.comp (R.measurable_run ξ π t)
  have hc (t : ℕ) (ω) : f t ω = R.cost h (u ω t).1 (u ω t).2 := R.shifted_cost h _ _
  let s := R.project h ξ
  obtain ⟨C,hC⟩ := (show IsCompact (R.base_interval s a) from isCompact_Icc).exists_bound_of_continuousOn
    (R.cont_m hh).continuousOn
  have hi : Integrable (fun ω => (τ ω : ℝ)) (R.experiment z) := by
    simpa using hτ.1.moment 1
  let F := fun ω => max C (R.waitBase h a s + R.waitSlope h * ((τ ω:ℝ)+(L:ℕ)))
  have hF : Integrable F (R.experiment z) :=
    (integrable_const C).sup ((integrable_const _).add ((hi.add (integrable_const _)).const_mul _))
  refine R.average_receipt (f := f) hh L a hm hF ?_ ?_
  · filter_upwards [R.experiment_ae z,he,hπ] with ω hd hr hw
    intro t
    refine ⟨R.shifted_nonneg hh (hw t).1,?_⟩
    rw [hc]
    exact (R.fit_path h a ξ ω hd).bound hh ha (R.physical_project h hξ) hr hC t
  · filter_upwards [R.experiment_ae z,he] with ω hd hr
    have hf : R.FitPath a h ω.2 (u ω) := R.fit_path h a ξ ω hd
    filter_upwards [eventually_ge_atTop (τ ω)] with t ht
    have hp : (u ω t).2.2 = a := ((hr t).mp ht).2
    rw [hc,cost,(hf.after hh ha hr (Nat.add_le_add_right ht (L:ℕ))).2.2.2.2,
      R.front_shift hf.step,hp]
    rfl

theorem fit_proof : R.fitGoal := by
  intro L h hh a ha
  let π : R.Policy L trivialSeed := R.fitRule h a
  refine ⟨trivialSeed,π,R.fit_safe hh a,fun t u H _ => R.fit_orders h a t u H,
    fun ξ hξ => ?_⟩
  obtain ⟨τ,hτ,he⟩ := R.fit_entry hh a ξ trivialSeed
  refine ⟨R.fit_average hh ha hξ hτ he,τ,hτ,?_⟩
  filter_upwards [he,R.experiment_ae trivialSeed] with ω he' hd
  have hf := R.fit_path h a ξ ω hd
  refine ⟨he',fun t ht => ?_,fun t ht => hf.after hh ha he' ht⟩
  have hv : (R.project h (R.run ξ π ω t).1).1 - (R.run ξ π ω t).2.2 =
      (R.project h (R.run ξ π ω t).1).1 := hf.before he' ht
  exact sub_eq_self.mp hv

end OWMR.Retail
