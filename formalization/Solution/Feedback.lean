module

public import Solution.CoupledLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {μ : Measure (R.Pair L)}

theorem Ready.unique_law (H : R.Ready h C) (hu : R.Minimizes h μ) :
    R.UniqueLaw h C μ ∧ R.SupportControl h C.c μ := by
  have hs := H.band_support hu
  have ha := (H.on_graph hu).mono fun _ h => h.2
  exact ⟨⟨hu,H.prep.min_cost hu,fun _ hv => H.unique_measure hv hu,hs,ha,
      H.cont.mono hs,fun _ ht _ => H.unique (hs ht)⟩,
    C.V,C.f,H.prep.eqn.1,H.prep.selector,ha,H.cont.mono hs,
    fun _ ht => ⟨(hs ht).1.1,fun _ => H.unique (hs ht)⟩⟩

theorem uniqueness_proof (R : Retail) : R.uniquenessGoal := by
  intro L h C H
  obtain ⟨μ,hu,_⟩ := H.prep.best_law
  exact ⟨μ,H.unique_law hu⟩

end OWMR.Retail

namespace OWMR.Tasks

theorem feedback_proof (R : Retail) : feedback R :=
  ⟨R.compactStates_proof,R.static_proof,R.waiting_proof,R.boundaryValue_proof,R.limiting_proof,
    R.reset_proof,R.ready_proof,R.coalescence_proof,R.uniqueness_proof⟩

end OWMR.Tasks
