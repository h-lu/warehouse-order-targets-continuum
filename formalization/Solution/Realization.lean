module

public import Solution.Repair

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

variable (R : Retail) {L : ℕ+} {z : Seed} {B : Set ℝ} {ξ : R.Stock L} {π : R.Policy L z}

theorem realize_physical (hB : MeasurableSet B) {Q : Measure (R.PhysicalTape L)}
    (hQ : R.CausalPhysical B ξ Q) :
    ∃ (z : Seed) (π : R.Policy L z), R.Safe B π ∧ R.record ξ π = Q := by
  have := hQ.1.1
  have hs := (R.cont_step (L := L)).measurable
  obtain ⟨π,he⟩ := R.realize_causal (step := R.step) hs hQ.1
    (hQ.2.mono fun _ hu t => (hu.2 t).2.2)
  have h0 : R.initialLaw Q = Measure.dirac ξ := by
    unfold initialLaw
    rw [Measure.map_congr (g := fun _ => ξ) (hQ.2.mono fun _ hu => hu.1)]
    simp
  rw [h0,R.record_initial (step := R.step) hs] at he
  change R.record ξ π = Q at he
  subst Q
  have ha : R.Admissible B ξ π := by
    have hm := R.record_map (f := R.run ξ π) (R.run_adapted ξ π)
    exact (ae_of_ae_map hm.aemeasurable hQ.2).mono fun ω hω t =>
      ⟨(hω.2 t).1,(hω.2 t).2.1⟩
  obtain ⟨ρ,hρ,hr⟩ := R.repair_policy hB ha
  exact ⟨randomSeed,ρ,hρ,R.record_congr hr⟩

theorem N_record (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) :
    R.N h ξ π = R.recordCost h (R.record ξ π) := by
  funext T
  have hm : Measurable (fun u : R.PhysicalTape L => ∑ t ∈ Finset.range T,
      ENNReal.ofReal (R.charge h (u t).1.1 (u t).1.2 (u t).2)) :=
    Finset.measurable_fun_sum _ (fun t _ =>
      ((R.cont_charge h).measurable.comp (measurable_pi_apply t)).ennreal_ofReal)
  exact (lintegral_map hm (R.record_map (f := R.run ξ π) (R.run_adapted ξ π))).symm

theorem realization_proof : R.realizationGoal := by
  intro L ξ hξ B hB
  refine ⟨fun Q => ⟨R.realize_physical hB,?_⟩,fun z π hπ =>
    ⟨R.causal_record hB hπ,R.repair_policy hB hπ⟩,fun z π => R.safe_admissible hξ,fun h => ?_⟩
  · rintro ⟨z,π,hπ,rfl⟩
    exact R.causal_record hB (R.safe_admissible hξ hπ)
  · unfold value
    congr 1
    ext v
    constructor
    · rintro ⟨z,π,hπ,he⟩
      obtain ⟨ρ,hρ,hr⟩ := R.repair_policy hB hπ
      refine ⟨z,ρ,hρ,?_⟩
      rwa [R.N_record,R.record_congr hr,← R.N_record]
    · rintro ⟨z,π,hπ,he⟩
      exact ⟨z,π,R.safe_admissible hξ hπ,he⟩

theorem value_law (h : ℝ) (hξ : R.Valid ξ) (hB : MeasurableSet B) :
    R.value h ξ B = sInf {v | ∃ Q : Measure (R.PhysicalTape L),
       R.CausalPhysical B ξ Q ∧ upperAverage (R.recordCost h Q) = v} := by
  unfold value
  congr 1
  ext v
  constructor
  · rintro ⟨z,π,hπ,rfl⟩
    exact ⟨_,R.causal_record hB hπ,congrArg upperAverage (R.N_record h ξ π).symm⟩
  · rintro ⟨Q,hQ,rfl⟩
    obtain ⟨z,π,hπ,rfl⟩ := R.realize_physical hB hQ
    exact ⟨z,π,R.safe_admissible hξ hπ,congrArg upperAverage (R.N_record h ξ π)⟩

theorem lawValue_proof : R.lawValueGoal := by
  intro L h _ ξ hξ
  refine ⟨fun _ π => R.N_record h ξ π,fun _ => R.value_law h hξ, fun J _ => ?_⟩
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨B,Q,hB,hQ,rfl⟩
    unfold gJ
    refine sInf_le_of_le (b := R.value h ξ (B : Set ℝ)) ⟨B,hB,rfl⟩ ?_
    rw [R.value_law h hξ B.measurableSet]
    exact sInf_le ⟨Q,hQ,rfl⟩
  · apply le_sInf
    rintro _ ⟨B,hB,rfl⟩
    rw [R.value_law h hξ B.measurableSet]
    apply le_sInf
    rintro _ ⟨Q,hQ,rfl⟩
    exact sInf_le ⟨B,Q,hB,hQ,rfl⟩

end OWMR.Retail
