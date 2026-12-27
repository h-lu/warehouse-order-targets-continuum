module

public import Solution.DiscountEquation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a b : R.Action} {u v : ℝ}

theorem mix_sum (x y : R.Vec) (u v : ℝ) :
    ∑ i, (u • x + v • y) i = u * ∑ i, x i + v * ∑ i, y i := by
  simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem convex_reduced (L : ℕ+) : Convex ℝ {s : R.State L | R.Reduced s} := by
  intro s hs t ht u v hu hv _
  refine ⟨⟨?_,fun i j h => ?_⟩,fun i => ?_⟩
  · rw [Prod.fst_add,Prod.smul_fst,Prod.smul_fst,R.mix_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hs.1.1 hu) (mul_le_mul_of_nonneg_left ht.1.1 hv)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hs.1.2 h) hu)
      (mul_le_mul_of_nonneg_left (ht.1.2 h) hv)
  · exact add_nonneg (mul_nonneg hu (hs.2 i)) (mul_nonneg hv (ht.2 i))

theorem mix_allowed (ha : R.Allowed s a) (hb : R.Allowed t b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    R.Allowed (u • s + v • t) (u • a + v • b) := by
  refine ⟨⟨⟨?_,?_⟩,fun i => ?_⟩,fun i => ?_⟩
  · rw [Prod.fst_add,Prod.smul_fst,Prod.smul_fst,R.mix_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left ha.1.1.1 hu) (mul_le_mul_of_nonneg_left hb.1.1.1 hv)
  · exact add_le_add (mul_le_mul_of_nonneg_left ha.1.1.2 hu) (mul_le_mul_of_nonneg_left hb.1.1.2 hv)
  · exact add_le_add (mul_le_mul_of_nonneg_left (ha.1.2 i) hu)
      (mul_le_mul_of_nonneg_left (hb.1.2 i) hv)
  · exact add_nonneg (mul_nonneg hu (ha.2 i)) (mul_nonneg hv (hb.2 i))

theorem mix_next (s t : R.State L) (a b : R.Action) (he : u+v = 1) (D : R.Vec) :
    R.nextState (u • s + v • t) (u • a + v • b) D =
      u • R.nextState s a D + v • R.nextState t b D := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [nextState]
    linear_combination -D i * he
  · by_cases hj : j.val + 1 < (L:ℕ) <;> simp [nextState,hj] <;>
      linear_combination -(∑ i, D i) * he

theorem mix_cost (h : ℝ) (s t : R.State L) (a b : R.Action) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (he : u+v = 1) :
    R.cost h (u • s + v • t) (u • a + v • b) ≤ u * R.cost h s a + v * R.cost h t b := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (R.convex_phi i h).2 (mem_univ (a.1 i)) (mem_univ (b.1 i)) hu hv he
  simp only [smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hl
  simp only [cost,allocationCost,front,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination hl - R.refCost h * he

end OWMR.Retail
