module

public import Solution.ReceiptStep

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a : R.Action}
    {F : ℕ → R.State L → ℝ}

theorem Interior.boundary_choice (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) (hs : R.Reduced s) :
    ∃ a, R.CompactChoice s a ∧ R.Optimal (R.threshold L)
      (R.receipt L (R.threshold L) (R.edge L)) (R.boundaryValue F) s a := by
  obtain ⟨a,ha,he⟩ := hf.dispatch_exists hs (R.boundaryP_bounds s).2.1
  exact ⟨a,⟨ha.1,(R.boundaryP_bounds s).1.trans_eq he.symm⟩,
    (H.boundary_spec hf hs ha.1).2.mpr ⟨he,ha⟩⟩

theorem Interior.boundary_bellman (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) :
    R.Bellman (R.threshold L) (R.receipt L (R.threshold L) (R.edge L))
      (R.boundaryValue F) := by
  refine ⟨fun s hs a ha => ⟨R.next_integrable (H.boundary_cont hf) hs ha,
    (H.boundary_spec hf hs ha).1⟩,?_⟩
  obtain ⟨f,hm,he⟩ := R.measurable_choice (((R.objective_cont (R.threshold L)
    (H.boundary_cont hf)).mono R.restricted_sub).lowerSemicontinuousOn)
  refine ⟨f,hm,fun s hs => ⟨(he s hs).1.1,le_antisymm
    (H.boundary_spec hf hs (he s hs).1.1).1 ?_⟩⟩
  obtain ⟨a,ha,ho⟩ := H.boundary_choice hf hs
  exact ((he s hs).2 _ ha).trans_eq ho.2.symm

theorem Interior.dispatch (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) (hs : R.Reduced s)
    (ho : R.Optimal (R.threshold L) (R.receipt L (R.threshold L) (R.edge L))
      (R.boundaryValue F) s a) :
    a.2 = R.boundaryP s ∧ R.DispatchMin (R.threshold L) F s a :=
  (H.boundary_spec hf hs ho.1).2.mp ho

end OWMR.Retail
