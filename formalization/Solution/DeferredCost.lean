module

public import Solution.DeferBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

def meanCharge (R : Retail) {L : ℕ+} (h : ℝ) (u : R.Joint L) (j : ℕ) :=
  (R.cost h (u j).1.1.1 (u j).1.1.2 + R.cost h (u j).1.2.1 (u j).1.2.2)/2

theorem ReducedRun.unchanged (H : R.ReducedRun X D) (hz : arriving L e j = 0) (h : ℝ) :
    (R.restore X e j).2.1 = (X j).2.1 ∧
    R.cost h (R.restore X e j).1 (R.restore X e j).2 = R.cost h (X j).1 (X j).2 := by
  have he : (R.restore X e j).2.1 = (X j).2.1 := by
    simp only [restore,altered,H.cuts_none hz,add_zero]
  exact ⟨he,by rw [cost,he,restore,R.altered_front,hz,add_zero]; rfl⟩

theorem ReducedRun.restore_charge (H : R.ReducedRun X D) (e : ℕ → ℝ)
    {B : ℝ} (hb : ∀ i, R.P i + h ≤ B) (j : ℕ) :
    R.cost h (R.restore X e j).1 (R.restore X e j).2 + h * arriving L e j ≤
      R.cost h (X j).1 (X j).2 + B * (∑ i, R.cuts X e j i) := by
  have hn := (H.cuts_range e j).1
  have hl (i) := (R.phi_inc_bound i h ((X j).2.1 i) (y := R.cuts X e j i) (hn i)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (hb i) (hn i)) _)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  unfold cost allocationCost restore
  rw [R.altered_front]
  simp only [altered,Pi.add_apply]
  linarith

namespace DeferBounds
variable {c B : ℝ} (G : R.DeferBounds h κ γ c B C) (H : R.JointRun u)
    (he : ∀ t, e t ∈ Icc 0 (γ * R.discrepancy κ u t))
include G H he

theorem within : R.Deferrable (R.midPair u) e :=
  fun j => ⟨(he j).1,(he j).2.trans (H.defer_le G.pos (G.small.trans (min_le_right _ _)) j)⟩

theorem pay_cuts (j : ℕ) :
    B * (∑ i, R.cuts (R.midPair u) e j i) ≤ c * ∑ i, trunc (R.splitError u j i)^2 := by
  have hn : 0 ≤ ∑ i, trunc (R.splitError u j i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp := mul_nonneg G.cpos.le hn
  rw [H.mid.cuts_total (G.within H he)]
  by_cases hz : arriving L e j ≤ R.residual (R.midPair u j)
  · rwa [max_eq_right (sub_nonpos.mpr hz),mul_zero]
  have hj : (L:ℕ) ≤ j := le_of_not_gt fun h => hz (by rw [arriving_early h]; exact H.mid.res_nonneg _)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [arriving_receipt] at hz ⊢
  rcases H.residual_or_split κ t with hl|hl
  · have hγ := G.small.trans (min_le_left _ _)
    exact (hz ((he t).2.trans ((mul_le_mul_of_nonneg_right hγ
      (R.discrepancy_mem κ u t).1).trans (by linarith)))).elim
  have hh := (he t).2.trans (mul_le_mul_of_nonneg_left hl G.pos.le)
  have hm := max_le (sub_le_self (e t) (H.mid.res_nonneg (t+(L:ℕ)))) (he t).1
  refine (mul_le_mul_of_nonneg_left (hm.trans hh) G.Bpos.le).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right G.scale hn

theorem charge (j : ℕ) (hs : (u j).1.1.1 ∈ C.bandSet)
    (hf : (u j).1.1.2 = C.f (u j).1.1.1) :
    let x := R.restore (R.midPair u) e j
    R.cost h x.1 x.2 + h * arriving L e j ≤ R.meanCharge h u j :=
  (H.mid.restore_charge e G.charges j).trans
    ((add_le_add_right (G.pay_cuts H he j) _).trans (G.mid_charge j hs hf))

end DeferBounds
end OWMR.Retail
