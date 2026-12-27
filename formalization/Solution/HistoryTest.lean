module

public import Solution.HistoryMean

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem historyTest_proof (R : Retail) : R.historyTestGoal := by
  intro L h r e H
  dsimp only
  intro c V W C hc G
  obtain ⟨s,hs⟩ := (G.maximum C H.coord).1
  refine ⟨s,hs.1,fun f F => ?_⟩
  let a := R.edge L + e
  let x := R.atReceipt a f s R.A
  let g := fun D => R.slopeM h a W (x D)
  have neutral := fun u hu hx => G.history_neutral C hc H.rate H.coord hs F (u := u) hu hx
  have N := neutral R.A R.upper_box R.total_pos
  have same := R.sameReceipt_proof L h r e H c W f G F s hs.1
  obtain ⟨_,hi,he,h₀⟩ := same R.A R.upper_box R.total_pos
  have hleft : (fun D => R.leftW h a W (x D)) =ᵐ[R.stream] g := he.mono fun _ hy => hy.2.2.2.2.1
  have hright : (fun D => R.rightW h a W (x D)) =ᵐ[R.stream] g :=
    he.mono fun _ hy => hy.2.2.2.2.2.1
  have hmean : (∫ D, g D ∂R.stream) = h := le_antisymm
    ((integral_congr_ae hleft).ge.trans (N.left_bound F))
    ((N.right_bound F).trans (integral_congr_ae hright).le)
  refine ⟨neutral,hmean,fun hzero => (h₀ hzero).symm.trans
    (sub_eq_zero.mpr hmean),fun hp u hu hx => ?_⟩
  have hu' := interior_subset hu
  have hj := (neutral u hu' hx.1).1.comp_measurable (F.receipt_meas s u)
  have hS := (same u hu' hx.1).2.2.1
  obtain ⟨t,l,S,T⟩ := R.separability_proof L h r e H c W G
  have U := R.room_proof L h r e H hp c W t l G S T
  obtain ⟨i,O,_,ho,hO,_,hI⟩ :=
    R.strictHistory_proof L h r e H hp c W f t l G F S T U s hs.1 u hu hx
  let π := fun D : ℕ → R.Vec => fun j : Fin L => D j.val
  have hm : Measurable π := by unfold π; fun_prop
  have hπ : R.stream.map π = R.words L := R.stream_words Fin.val_injective
  rw [← hπ,Measure.map_apply hm ho.measurableSet] at hO
  refine hmean.symm.trans_lt (strict_integral hi hj ?_ hO ?_)
  · filter_upwards [hS] with D hD
    exact (R.slopeM_congr h a W hD.1).le.trans hD.2.2.2.2.2.2
  · filter_upwards [hS,hI] with D hD hD' hmem
    exact (R.slopeM_congr h a W hD.1).trans_lt (hD' hmem).2.2.2.2

end OWMR.Retail
