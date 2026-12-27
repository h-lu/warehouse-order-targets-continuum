module

public import Solution.LargeFlows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {x y : R.Pair L}
  {u v : R.Out} {p e ρ : ℝ}
  {r d : R.Out} {δ : ℝ}

theorem neg_subadd (x y : ℝ) :
    max (-(x+y)) 0 ≤ max (-x) 0 + max (-y) 0 :=
  max_le (by rw [neg_add]; exact add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem neg_increase (u v r : R.Out) :
    R.massNeg (R.flowBounds u r - v) ≤
      (∑ i, max (-(u i - v i)) 0) + ∑ i, max (-R.ships r i) 0 := by
  have ht (i) (_ : i ∈ Finset.univ) :
      max (-(R.flowBounds u r i.succ - v i.succ)) 0 ≤
        max (-(u i.succ - v i.succ)) 0 + max (-R.ships r i) 0 := by
    rw [R.flowBounds_succ,show R.ships u i + R.ships r i - v i.succ =
      (u i.succ - v i.succ) + R.ships r i by rw [R.ships_at u]; ring]
    exact neg_subadd _ _
  have hh := Finset.sum_le_sum ht
  rw [Finset.sum_add_distrib] at hh
  rw [R.massNeg_split,Fin.sum_univ_succ,Pi.sub_apply,R.flowBounds_zero,add_assoc]
  exact add_le_add_right hh _

theorem small_flow_error (hu : 0 ≤ u) (hp : 0 ≤ p) (hz : (∑ i, u i) = 0 → p = 0)
    (he : e = (∑ j, u j) - p) (hd : 0 ≤ δ) (hl : r 0 - δ ≤ e) :
    R.FlowSplit u (R.smallFlows u e) p ∧
      R.massNeg (R.flowBounds u r - R.smallFlows u e) ≤ R.massNeg r + δ := by
  obtain ⟨hs,ht⟩ := R.small_feasible hu hp hz he
  refine ⟨hs,(R.neg_increase _ _ _).trans ?_⟩
  have ha : max (-e) 0 ≤ max (-r 0) 0 + δ := max_le
    (by linarith [le_max_left (-r 0) 0]) (add_nonneg (le_max_right _ _) hd)
  rw [ht,R.massNeg_split]
  linarith

theorem large_flow_error (hu : 0 ≤ u) (hρ : 0 < ρ) (hm : ∀ i, ρ ≤ R.ships u i)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hs : (∑ j, R.flowBounds u r j) = p + e) :
    let v := R.largeFlows (R.flowBounds u r) e
    R.FlowSplit u v p ∧
      R.massNeg (R.flowBounds u r - v) = (∑ i, max (-(R.ships u i + R.ships r i)) 0) ∧
      R.massNeg (R.flowBounds u r - v) ≤ max (R.massNeg r - ρ) 0 := by
  intro v
  obtain ⟨ha,hb⟩ := R.large_feasible hp he hs
  have hz (j) (hj : u j = 0) : v j = 0 := by
    cases j using Fin.cases with
    | zero => exact ha.preserves _ (by rw [R.flowBounds_zero,hj])
    | succ i => exact ((hρ.trans_le (hm i)).ne' hj).elim
  have ht : R.massNeg (R.flowBounds u r - v) = ∑ i, max (-(R.ships u i + R.ships r i)) 0 := by
    simp only [massNeg,Pi.sub_apply,v,hb]
    rw [Fin.sum_univ_succ,R.flowBounds_zero,max_eq_right (neg_nonpos.mpr (hu 0)),zero_add]
    simp only [R.flowBounds_succ]
  exact ⟨⟨ha.nonneg,ha.sum,hz⟩,ht,ht.le.trans (R.neg_decrease u r hρ hm)⟩

end OWMR.Retail
