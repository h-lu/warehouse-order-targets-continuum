module

public import Solution.Telescope

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {h c B P : ℝ} {V : R.State L → ℝ}
  {S K A : ℝ → ℝ} {f : R.State L → R.Action} {ξ : R.Stock L} {π : R.Policy L z}
  {τ : z.Ω × (ℕ → R.Vec) → ℕ}

theorem Equation.attains (H : R.Equation h c V P A S K)
    (hh : h ∈ R.rates) (hf : R.Selector h c V f) : R.Attains h c V f := by
  intro s hs
  refine ⟨⟨trivialSeed,R.uses_exists hf.1 _ _⟩,?_⟩
  intro z ρ hu
  have hρ := R.uses_follows hs (fun _ h' => (hf.2 _ h').1) hu
  have he : R.OptimalRun (R.experiment z) h c V (R.path s ρ) Prod.snd := by
    refine ⟨fun t => R.adapted_day (R.path_adapted s ρ t),?_⟩
    filter_upwards [R.experiment_ae z,hρ,hu] with ω hd hω hw j
    exact ⟨hd _,(hω j).1,by rw [hw]; exact hf.2 _ (hω j).1,R.path_step _ _ _ _⟩
  have hB : ∀ᵐ ω ∂R.experiment z, ‖(R.path s ρ ω 0).1‖ ≤ ‖s‖ :=
    Eventually.of_forall fun _ => le_rfl
  refine ⟨hρ,⟨_,fun T => ⟨(he.integrable H hB T).1,(he.integrable H hB T).2.2,?_⟩⟩,
    he.average hh H hB⟩
  simpa only [bundle,R.path_zero,integral_const,probReal_univ,one_smul,planTotal] using
    he.exact_cost hh H hB T

theorem post_entry (H : R.Equation h c V P A S K) (hh : h ∈ R.rates)
    (hξ : R.Valid ξ) (hπ : R.Admissible univ ξ π) (ht : R.EntryDate z τ)
    (hi : (∫⁻ ω, ∑ j ∈ Finset.range (τ ω), ENNReal.ofReal
      (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2) ∂R.experiment z) < ⊤)
    (hp : ∀ᵐ ω ∂R.experiment z, ‖(R.transformed h ξ π ω (τ ω)).1‖ ≤ B ∧
      ∀ j ≥ τ ω, R.Reduced (R.transformed h ξ π ω j).1 ∧
      R.Optimal h c V (R.transformed h ξ π ω j).1 (R.transformed h ξ π ω j).2) :
    upperAverage (R.N h ξ π) = ENNReal.ofReal c := by
  let x := fun ω j => R.transformed h ξ π ω (τ ω+j)
  let D := fun (ω : z.Ω × (ℕ → R.Vec)) j => ω.2 (τ ω+j)
  have he : R.OptimalRun (R.experiment z) h c V x D := by
    refine ⟨fun t => R.entry_day (ht.add t) (R.transformed h ξ π) (R.transformed_adapted _ _ _),?_⟩
    filter_upwards [R.experiment_ae z,hp] with ω hd hω j
    have hy := hω.2 _ (Nat.le_add_right _ j)
    exact ⟨hd _,hy.1,hy.2,R.transformed_step _ _ _ _ _⟩
  have hB : ∀ᵐ ω ∂R.experiment z, ‖(x ω 0).1‖ ≤ B := hp.mono fun _ h => h.1
  refine le_antisymm ?_ ((R.physical_lower H.1 hh H.2.1 hξ hπ).trans (lower_upper _))
  rw [← (R.averages_equal hh hπ).1]
  refine le_trans (shift_averages (M := R.M h ξ π) (N := R.bundle (R.experiment z) h x)
    (k := 0) hi.ne (Eventually.of_forall fun T => ?_)).1 (he.average hh H hB).limsup_eq.le
  have hm : Measurable (fun ω => ∑ j ∈ Finset.range T,
      ENNReal.ofReal (R.cost h (x ω j).1 (x ω j).2)) :=
    Finset.measurable_fun_sum _ (fun j _ =>
      ((R.cont_cost h).measurable.comp (he.fresh j).measurable.fst).ennreal_ofReal)
  rw [Nat.add_zero,bundle,← lintegral_add_left hm]
  apply lintegral_mono
  intro ω
  refine (Finset.sum_le_sum_of_subset (f := fun j => ENNReal.ofReal
    (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2))
    (Finset.range_mono (Nat.le_add_left T (τ ω)))).trans ?_
  rw [Finset.sum_range_add,add_comm]
  simp only [x,transformed,R.shifted_cost,le_refl]

end OWMR.Retail
