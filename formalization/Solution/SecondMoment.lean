module

public import Solution.DifferenceMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


open scoped Classical

theorem secondMoment_proof (R : Retail) : R.secondMomentGoal := by
  intro L h C H
  refine ⟨H.negative_drift,fun m hm => ?_⟩
  obtain ⟨l,hl,ha⟩ := jump_small hm
  obtain ⟨B,hB,hb⟩ := C.moment ha hl
  exact ⟨l,jumpMean C m l,B,8*B+2,hl,ha,hB,by positivity,rfl,fun k =>
    ⟨(C.walkExp_mean m l k).1,(C.walkExp_mean m l k).2,(hb k).2⟩,
    fun J hj hf s hs k =>
      ⟨fun D hd => (H.grid_run hj hs hd).drift_compare hm hf k,
        H.totalError_int hm hj hf hs k (hb k).1 (hb k).2⟩⟩

end OWMR.Retail
