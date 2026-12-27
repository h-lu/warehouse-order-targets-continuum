module

public import Solution.LargeTotal

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B w : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}
  {f : R.State L → R.Vec} {s : R.State L} {D : ℕ → R.Vec} {u : R.Vec}

theorem upper_box (R : Retail) : R.A ∈ R.box := ⟨R.A_nonneg,le_rfl⟩

theorem X_last (R : Retail) (L : ℕ+) (D : ℕ → R.Vec) :
    R.X L (fun j => D j.val) =
      (∑ k ∈ Finset.range ((L:ℕ)-1), ∑ i, D k i) + ∑ i, D ((L:ℕ)-1) i := by
  rw [X,Fin.sum_univ_eq_sum_range (fun k => ∑ i, D k i)]
  conv_lhs => rw [← Nat.sub_add_cancel L.pos,Finset.sum_range_succ]

namespace CapProblem
variable (P : R.CapProblem h r e c V t l)
  (F : R.FixedSelector h (R.edge L + e) c V f) (hs : s ∈ R.fixedSet L (R.edge L + e))
include P F hs

theorem high_caps (hd : ∀ k, D k ∈ R.box) :
    let y := R.atReceipt (R.edge L + e) f s R.A D
    R.front y ∈ Ioo 0 r → ∀ i, R.front y < y.1 i := by
  intro y hb
  let a := R.edge L + e
  let x := R.fixedWalk a f (R.beforeOrder a f s R.A) D ((L:ℕ)-1)
  let z := D ((L:ℕ)-1)
  have A : R.Arrived a e x := P.offset.arrivals F hs R.upper_box hd _
  have he : y.1 = f x + z := R.receipt_fst _ _ _ _ _
  by_cases hu : ∀ i, R.front y < z i
  · intro i
    rw [he,Pi.add_apply]
    exact (hu i).trans_le (le_add_of_nonneg_left ((F.2 _ A.mem).1.2 i))
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  have hxy : R.front x = R.front y + (R.total - ∑ j, z j) := by
    unfold x y atReceipt z
    rw [R.pre_front,R.walk_front,R.X_last]
    unfold a total
    ring
  have hx : r ≤ R.front x := by
    have hl : R.A i - z i ≤ R.total - ∑ j, z j := R.demand_loss (hd _) _
    linarith [R.d_le i,P.offset.small,P.offset.rpos]
  have hy : y = R.fixedNext a (R.tail x) (f x) z :=
    (R.walk_receipt_step a f (R.beforeOrder a f s R.A) D).trans
      (R.fixedNext_tail _ _ _ _).symm
  intro j
  have hm : e < f x j := by
    rw [P.large_action A F hx]
    exact (P.offset.large ⟨hx,A.bound⟩ j).1
  have hz : R.front y ≤ z j + e := hy ▸ SmallOffset.cap_le A.generated (f x) (hd _) j
  rw [he,Pi.add_apply]
  linarith

theorem compare_receipts (hu : u ∈ R.box) :
    let a := R.edge L + e
    let x := R.atReceipt a f s R.A
    let y := R.atReceipt a f s u
    ∀ᵐ D ∂R.stream,
      (x D).2 = (y D).2 ∧ R.front (x D) = a + R.X L (fun j => D j.val) ∧
      R.tail (x D) ∈ R.generated L a ∧
      DifferentiableAt ℝ (R.fixedM h a V (R.tail (x D))) (R.front (x D)) ∧
      R.leftW h a V (x D) = R.slopeM h a V (x D) ∧
      R.rightW h a V (x D) = R.slopeM h a V (x D) ∧
      R.slopeM h a V (y D) ≤ R.leftW h a V (y D) := by
  intro a x y
  let z := R.beforeOrder a f s R.A
  filter_upwards [R.stream_ae,P.smooth f z,R.walk_avoids a f z 0,R.walk_avoids a f z r,
    R.walk_avoids a f z (R.d+e)] with D hD hd h₀ hr he
  obtain ⟨A,hx,_⟩ := P.offset.endpoint F hs R.upper_box hD
  have hxy : (x D).2 = (y D).2 := R.walk_same _ _ _ _ _
  have hf : R.front (x D) = R.front (y D) := congrFun hxy _
  have ht : R.tail (x D) = R.tail (y D) := by unfold tail; rw [hxy]
  have hl := P.away_deriv A h₀ hr he hd (P.high_caps F hs hD)
  refine ⟨hxy,hx,A.generated,hd,
    (hl.differentiableAt.derivWithin (uniqueDiffWithinAt_Iio _)).trans hl.deriv,
    (hl.differentiableAt.derivWithin (uniqueDiffWithinAt_Ioi _)).trans hl.deriv,?_⟩
  have B := (P.offset.endpoint F hs hu hD).1
  have hd' : DifferentiableAt ℝ (R.fixedM h a V (R.tail (y D))) (R.front (y D)) := by
    rw [← hf,← ht]; exact hd
  by_cases hb : R.front (y D) ∈ Ioo 0 r
  · exact (R.capSlope_proof L h r e P.offset c V t l P.value P.sep P.splits _ B.mem
      B.generated hb B.slack hd').2.1
  have hv := P.away_deriv B (hf.symm ▸ h₀) (hf.symm ▸ hr) (hf.symm ▸ he) hd'
    (fun h => (hb h).elim)
  exact ((hv.differentiableAt.derivWithin (uniqueDiffWithinAt_Iio _)).trans hv.deriv).ge

end CapProblem
end OWMR.Retail
