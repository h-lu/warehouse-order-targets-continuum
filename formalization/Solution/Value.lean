module

public import Solution.EnterSelector

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem verification_proof : R.verificationGoal := by
  intro L h hh c V P M S K H
  obtain ⟨f,hf⟩ := H.1.2.1.2
  obtain ⟨_,z,π,hπ,he⟩ := R.selectorEntry_proof L h hh c V P M S K H f hf
  refine ⟨⟨H.2.1,?_⟩,fun _ ha => H.attains hh ha,?_,R.process_lower H.1 hh H.2.1,?_,
    fun _ hu => H.1.law hh H.2.1 hu⟩
  · intro ξ hξ
    refine le_antisymm (sInf_le ⟨z,π,R.safe_admissible hξ hπ,(he ξ hξ).1⟩) (le_sInf ?_)
    rintro _ ⟨w,ρ,hρ,rfl⟩
    exact (R.physical_lower H.1 hh H.2.1 hξ hρ).trans (lower_upper _)
  · intro ξ hξ
    exact ⟨⟨z,π,R.safe_admissible hξ hπ,(he ξ hξ).1⟩,
      fun _ _ hρ => R.physical_lower H.1 hh H.2.1 hξ hρ⟩
  · have hz := R.zero_valid L
    have hle := (lower_upper _).trans (he 0 hz).1.le
    obtain ⟨μ,hu,hm⟩ := R.physical_law hh hz (R.safe_admissible hz hπ)
      (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
    exact ⟨μ,hu,le_antisymm (hm.trans hle) (H.1.law hh H.2.1 hu).1⟩

theorem value_proof : R.valueGoal := by
  refine ⟨R.physicalOccupation_proof,?_⟩
  intro L I hI
  obtain ⟨P,M,S,K,H⟩ := R.equation_proof L I hI
  choose! g V he using H
  exact ⟨g,V,P,M,S,K,fun h hh =>
    ⟨he h hh,R.verification_proof L h (hI.rate hh) _ _ _ _ _ _ (he h hh)⟩⟩

end OWMR.Retail

namespace OWMR.Tasks

theorem value_proof (R : Retail) : value R :=
  ⟨R.growth_proof,R.postponement_proof,R.compactChoice_proof,R.selector_proof,
    R.finiteValue_proof,R.discount_proof,R.discountBounds_proof,R.boundaryComparison_proof,
    R.span_proof,R.slack_proof,R.equation_proof,R.selectorEntry_proof,R.verification_proof,
    R.value_proof⟩

end OWMR.Tasks
