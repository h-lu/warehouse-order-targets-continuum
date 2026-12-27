module

public import Solution.LowCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem gridEntry_proof (R : Retail) : R.gridEntryGoal := by
  intro L h C H J hj
  let π : R.Policy L trivialSeed := C.gridRule h (H.grid_adapted hj)
  have hπ : R.Safe (C.levels h J) π := C.grid_safe h (H.grid_adapted hj)
  refine ⟨trivialSeed,π,hπ,fun ξ hξ => ?_⟩
  obtain ⟨N,hn,hE⟩ := R.fill_date trivialSeed ‖R.project h ξ‖ (R.waitLength L)
  let τ := fun ω => N ω + ((L:ℕ)+1)
  have ht : R.EntryDate trivialSeed τ := hn.add _
  have hp : ∀ᵐ ω ∂R.experiment trivialSeed, R.LowPath ω.2 (N ω) (R.transformed h ξ π ω) :=
    (hE.and (R.experiment_ae _)).mono fun _ hω => C.low_path hj (H.grid_adapted hj) hξ hω.2 hω.1
  have hi := low_integral H.prep.rate hn hp
  refine ⟨τ,ht,hi,(R.restart_proof _ _ ht).2 (R.State L)
    (fun t ω => (R.transformed h ξ π ω t).1) (fun t => (R.transformed_adapted h ξ π t).fst),?_⟩
  filter_upwards [hp,hE] with ω P he
  have hw := low_no_flow P
  have hu := R.flushed (((he _).mp (le_refl (N ω))).1) hw
  dsimp only [τ]
  rw [Nat.add_sub_cancel]
  refine ⟨rfl,hw,⟨P.valid _,P.entry.1⟩,P.entry.2,hu.1,hu.2,fun j hj => P.period hj,
    P.band H,?_,H.grid_after hj hξ P.box he rfl⟩
  rw [← Nat.add_assoc,Nat.add_sub_cancel]
  exact P.last_retail

end OWMR.Retail
