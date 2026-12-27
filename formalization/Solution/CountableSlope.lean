module

public import Solution.Arrivals

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem convex_countable {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    {x | ¬ DifferentiableAt ℝ f x}.Countable := by
  let l := fun x => derivWithin f (Iio x) x
  let r := fun x => derivWithin f (Ioi x) x
  have hu (x : ℝ) : x ∈ interior (univ : Set ℝ) := by simp
  have hn (x : ℝ) (hx : ¬ DifferentiableAt ℝ f x) : l x < r x := by
    apply (hf.leftDeriv_le_rightDeriv_of_mem_interior (hu x)).lt_of_ne
    intro he
    apply hx
    apply HasDerivAt.differentiableAt (f' := l x)
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    refine ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
      (hf.hasDerivWithinAt_leftDeriv_of_mem_interior (hu _)),?_⟩
    rw [show l x = r x from he]
    exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (hu _))
  have hd (x y : ℝ) (h : x < y) : Disjoint (Ioo (l x) (r x)) (Ioo (l y) (r y)) := by
    have he : r x ≤ l y :=
      (hf.rightDeriv_le_slope_of_mem_interior (hu x) (mem_univ y) h).trans
        (hf.slope_le_leftDeriv_of_mem_interior (mem_univ x) (hu y) h)
    exact Set.disjoint_left.mpr fun _ hx hy => (hx.2.trans_le he).not_ge hy.1.le
  apply Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => Ioo (l x) (r x)) _
    (fun _ _ => isOpen_Ioo) (fun x hx => nonempty_Ioo.mpr (hn x hx))
  intro x _ y _ h
  exact h.lt_or_gt.elim (hd _ _) (fun he => (hd _ _ he).symm)

theorem total_avoid_countable (R : Retail) (x : ℝ) {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ D ∂R.day, x + (∑ i, D i) ∉ S := by
  have hn : ∀ᵐ D ∂R.day, ∀ y ∈ S, ¬ (∑ i, D i) = y-x := by
    refine (ae_ball_iff hS).mpr fun y _ => ae_iff.mpr ?_
    simp only [not_not]
    exact R.day_sum_null _
  exact hn.mono fun D hD h => hD _ h (by ring)

end OWMR.Retail
