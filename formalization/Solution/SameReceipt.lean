module

public import Solution.HighHistory

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B w : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}
  {f : R.State L → R.Vec} {s : R.State L} {D : ℕ → R.Vec} {u : R.Vec}

namespace CapProblem
variable (P : R.CapProblem h r e c V t l)
include P

theorem zero_cost (hz : ζ ∈ R.generated L (R.edge L + e)) (he : e = 0) :
    R.fixedM h (R.edge L + e) V ζ =
      fun x => R.m h x + h*x + (R.continuation (R.edge L + e) V ζ (R.allAt e) - R.refCost h) := by
  have hj (v : R.Vec) (hv : 0 ≤ v) :
      R.fixedJ h (R.edge L + e) V ζ v =
        R.continuation (R.edge L + e) V ζ (R.allAt e) + ∑ i, R.phi h i (v i) := by
    rw [P.details.sum h hz hv]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [piece,P.details.flat hz i (he.le.trans (hv i)),add_zero]
  funext x
  obtain ⟨w,Q⟩ := P.offset.open_exists P.details hz x
  have G := R.greedy_split P.offset.rate x
  have hu := Q.least _ G.1 G.2.1
  rw [hj _ Q.nonneg,hj _ G.1] at hu
  have hl := R.m_le P.offset.rate Q.total
  have hg := G.2.2
  rw [← Q.eq,hj _ Q.nonneg]
  unfold allocationCost at hl hg
  linarith

theorem zero_slope (hz : ζ ∈ R.generated L (R.edge L + e)) (he : e = 0) (b : ℝ) :
    deriv (R.fixedM h (R.edge L + e) V ζ) b - h = deriv (R.m h) b := by
  rw [P.zero_cost hz he]
  have hm := (R.diff_m P.offset.rate b).hasDerivAt
  rw [((hm.fun_add ((hasDerivAt_id' b).const_mul h)).add_const _).deriv,mul_one,add_sub_cancel_right]

theorem zero_mean (F : R.FixedSelector h (R.edge L + e) c V f)
    (hs : s ∈ R.fixedSet L (R.edge L + e))
    (hi : Integrable (fun D => R.slopeM h (R.edge L + e) V (R.atReceipt (R.edge L + e) f s R.A D))
      R.stream) (he : e = 0) :
    (∫ D, R.slopeM h (R.edge L + e) V (R.atReceipt (R.edge L + e) f s R.A D) ∂R.stream) - h =
      deriv (R.receipt L h) (R.edge L) := by
  let π := fun D : ℕ → R.Vec => fun j : Fin L => D j.val
  have hm : Measurable π := by unfold π; fun_prop
  have hp : R.stream.map π = R.words L := R.stream_words Fin.val_injective
  have hi' := R.integrable_deriv_m_X P.offset.rate L (R.edge L)
  rw [← hp] at hi'
  have hsub := integral_sub hi (integrable_const h)
  rw [integral_const,probReal_univ,one_smul] at hsub
  rw [← hsub,R.deriv_receipt P.offset.rate,← hp,integral_map hm.aemeasurable hi'.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [R.stream_ae] with D hD
  obtain ⟨A,hx,_⟩ := P.offset.endpoint F hs R.upper_box hD
  rw [slopeM,P.zero_slope A.generated he,hx,he,add_zero]

end CapProblem

theorem sameReceipt_proof (R : Retail) : R.sameReceiptGoal := by
  intro L h r e H
  dsimp only
  intro c V f G F s hs u hu _
  obtain ⟨t,l,S,T⟩ := R.separability_proof L h r e H c V G
  have P : R.CapProblem h r e c V t l := ⟨H,G,S,T⟩
  have he := P.compare_receipts F hs hu
  have hm := F.before_mem H.coord.2.le hs R.upper_box
  have hi := F.left_on_stream G H.coord.2 hm
    (by rw [R.before_back]; exact lt_add_of_pos_right _ R.total_pos)
  have hi' := hi.congr (he.mono fun _ hd => hd.2.2.2.2.1)
  exact ⟨by rw [R.before_back,add_sub_cancel_left],hi',he,P.zero_mean F hs hi'⟩

end OWMR.Retail
