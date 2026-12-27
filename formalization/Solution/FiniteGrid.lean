module

public import Solution.MeanGrid

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem finiteGrid_proof (R : Retail) : R.finiteGridGoal := by
  intro Hden L h C H m hm
  obtain ⟨K,hK,hl⟩ := R.linear_proof L h C H
  obtain ⟨_,_,_,B,_,_,_,hB,_,_,hmom⟩ := (R.secondMoment_proof L h C H).2 m hm
  obtain ⟨A,hA,hk⟩ := Hden.common_lip
  have hp := (H.prep.eqn.2.2.2.1 _ H.prep.radius_pos.le).1
  refine ⟨C.S C.radius + 1,K * (B+(1+((L:ℕ):ℝ))),A*B,
    by positivity,by positivity,by positivity,fun J hj hf s hs n => ?_⟩
  have hb : R.MomentBound (C.trajectory s) (C.rounded J s) (B*C.spacing J^2) :=
    fun k => (hmom J hj hf s hs k).2
  have hu := H.walk_int hs n
  have hv := H.grid_int hj hs n
  obtain ⟨hi,hi'⟩ := H.mean_linear hj hs hK.le hb (fun i h' => hl i h' J hj s hs) n
  exact ⟨hu,hv,(H.walk_discrepancy hs n).trans (le_add_of_nonneg_right zero_le_one),hi',
    (hb.path hA.le hk hu hv hi).trans_eq (congrArg (_ + ·) (by ring))⟩

end OWMR.Retail
