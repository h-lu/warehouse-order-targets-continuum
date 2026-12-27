module

public import Solution.ShadowPlan
public import Solution.Assembly

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {s y : R.State L} {π : R.Plan L z}
  {h : ℝ} {ξ η : R.Stock L}

theorem measurable_sum_cost (h : ℝ) (s : R.State L) (π : R.Plan L z) (N : ℕ) :
    Measurable (fun ω => ∑ t ∈ Finset.range N,
      ENNReal.ofReal (R.cost h (R.path s π ω t).1 (R.path s π ω t).2)) :=
  Finset.measurable_fun_sum _ fun t _ =>
    ((R.cont_cost h).measurable.comp (R.measurable_path s π t)).ennreal_ofReal

theorem start_comparison (hh : h ∈ R.rates)
    (hπ : R.Follows R.PhysicalState R.Capped s π) (hy : R.PhysicalState y) :
    ∃ ρ : R.Plan L z, R.Follows R.PhysicalState R.Capped y ρ ∧
      upperAverage (R.planTotal h y ρ) ≤ upperAverage (R.planTotal h s π) := by
  obtain ⟨ρ,τ,ht,hs⟩ := R.shadow_plan hπ hy
  let B := R.allocationCost h (R.back y) y.1
  let K := fun ω => ((τ ω:ℝ)+(L:ℕ)) * (B + R.waitSlope h * ((τ ω:ℝ)+(L:ℕ)))
  have hi : Integrable K (R.experiment z) := ht.1.delay_integrable L B _
  have hB : 0 ≤ B := R.allocation_nonneg hh ((R.back_le_front hy).trans hy.1)
  have hK : ∀ ω, 0 ≤ K ω := by
    intro ω
    have := R.waitSlope_nonneg hh
    unfold K
    positivity
  have hC := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall hK)).mpr hi
  refine ⟨ρ,hs.mono fun _ hω => hω.constraints,
    (shift_averages (k := L) (M := R.planTotal h y ρ) (N := R.planTotal h s π)
      hC (Eventually.of_forall fun N => ?_)).1⟩
  let F := fun ω => ∑ t ∈ Finset.range (N+(L:ℕ)),
    ENNReal.ofReal (R.cost h (R.path s π ω t).1 (R.path s π ω t).2)
  have hm : Measurable F := R.measurable_sum_cost _ _ _ _
  have he : R.planTotal h s π (N+(L:ℕ)) =
      ∫⁻ ω, F (R.delayed z (τ ω) ω) ∂R.experiment z := ((R.restart_law ht).lintegral_comp hm).symm
  rw [he,← lintegral_add_right _ (show Measurable (fun ω => ENNReal.ofReal (K ω)) by
    have := ht.1.1; unfold K; fun_prop)]
  exact lintegral_mono_ae (hs.mono fun ω hω => hω.cost_bound hh N)

theorem g_le_g (hh : h ∈ R.rates) (hξ : R.Valid ξ) (hη : R.Valid η) :
    R.g h ξ ≤ R.g h η := by
  unfold g value
  apply le_sInf
  rintro _ ⟨z,π,hπ,rfl⟩
  obtain ⟨_,ρ,hρ,_,he⟩ := (R.simulation_proof L h hh η hη z univ).1 π hπ
  obtain ⟨σ,hσ,hle⟩ := R.start_comparison hh hρ (R.physical_project h hξ)
  obtain ⟨π',hπ',_,he'⟩ := (R.simulation_proof L h hh ξ hξ z univ).2 σ hσ
    (Eventually.of_forall fun _ _ _ => mem_univ _)
  refine sInf_le_of_le (b := upperAverage (R.N h ξ π')) ?_ ?_
  · exact ⟨z,π',hπ',rfl⟩
  · rwa [← (R.averages_equal hh hπ').1,← (R.averages_equal hh hπ).1,he',← he]

theorem finite_bound (hh : h ∈ R.rates) (hξ : R.Valid ξ) :
    R.g h ξ ≤ ENNReal.ofReal (R.receipt L h (R.edge L)) := by
  obtain ⟨z,π,hπ,_,ha⟩ := R.fit_proof L h hh (R.edge L) le_rfl
  unfold g value
  apply sInf_le
  exact ⟨z,π,R.admissible_univ (R.safe_admissible hξ hπ),(ha ξ hξ).1⟩

theorem common_gain (L : ℕ+) (h : ℝ) (hh : h ∈ R.rates) : ∃ c, R.Gain L h c := by
  have hv := R.zero_valid L
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (R.finite_bound hh hv)
  refine ⟨(R.g h (0 : R.Stock L)).toReal, ENNReal.toReal_nonneg,fun ξ hξ => ?_⟩
  rw [ENNReal.ofReal_toReal hf]
  exact le_antisymm (R.g_le_g hh hξ hv) (R.g_le_g hh hv hξ)

end OWMR.Retail
namespace OWMR.Tasks

theorem balance_proof (R : Retail) : balance R :=
  ⟨R.receiptAccounting_proof,R.freeValue_proof,R.restart_proof,R.fit_proof,
    R.incompatible_proof,R.physicalBalance_proof⟩

end OWMR.Tasks
