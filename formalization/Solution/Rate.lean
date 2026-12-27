module

public import Solution.DynamicUpper

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem rateWitness_proof (R : Retail) : R.rateWitnessGoal := by
  intro L I hd
  obtain ⟨η,hη,h₁,h₂⟩ := R.transitionWitness_proof L I
  refine ⟨η,hη,h₁,fun h hh => ?_⟩
  obtain ⟨C,μ,W,H,hu,A,hr⟩ := h₂ h hh
  have ha := (R.component_proof hd L h C μ H hu W A).2
  obtain ⟨l,hl,hlo⟩ := R.dynamicLower_proof hd L h C μ H hu W A
  obtain ⟨m,B,K,_,_,hK,hhi⟩ := R.dynamicUpper_proof hd L h C H
  refine ⟨C,μ,W,H,hu,A,hr,ha,l,l+K,hl,lt_add_of_pos_right _ hK,fun J hj ξ hξ => ?_⟩
  obtain ⟨_,z,π,_,hπ⟩ := hhi J hj
  have ht := (hπ ξ hξ).2.2
  refine ⟨((hlo J (by omega)).2 ξ hξ).1,ht.1.trans (ht.2.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  exact add_le_add_right
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hl.le) (sq_nonneg _)) _

end OWMR.Retail

namespace OWMR.Tasks

theorem upper_proof (R : Retail) : upper R :=
  ⟨R.grid_proof,R.secondMoment_proof,R.perturbation_proof,R.reverse_proof,R.linear_proof,
    R.gridEntry_proof,R.finiteGrid_proof,R.dynamicUpper_proof,Retail.rate_form,R.rateWitness_proof⟩

theorem supporting_proof : supporting := fun R =>
  ⟨analytic_proof R,physical_proof R,balance_proof R,occupation_proof R,value_proof R,
    feedback_proof R,fixed_proof R,words_proof R,lower_proof R,upper_proof R,lead_proof R⟩

theorem allTasks_proof : allTasks :=
  ⟨supporting_proof,assemble_balance,assemble_transition,assemble_rate,assemble_supplement⟩

end OWMR.Tasks
