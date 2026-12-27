module

public import Solution.LinearTerm

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {K : ℝ}

theorem charge_remainder (R : Retail) (i : Fin R.n)
    (hk : ∀ x y : ℝ, |deriv (R.Gi i) x - deriv (R.Gi i) y| ≤ K * |x-y|) (x d : ℝ) :
    R.Gi i (x-d) - R.Gi i x ≤ -(deriv (R.Gi i) x * d) + K * |d|^2 := by
  have hl := support_line (R.convex_Gi i) (R.diff_Gi i (x-d)).hasDerivAt x
  have ht := (le_abs_self ((deriv (R.Gi i) x - deriv (R.Gi i) (x-d)) * d)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hk x (x-d)) (abs_nonneg d)))
  rw [sub_sub_cancel] at hl ht
  linarith

theorem ships_sum_le (R : Retail) (u v : R.Process L) (k : ℕ) :
    (∑ i, |R.ships (R.differences u v k) i|) ≤ R.totalError u v k := by
  rw [totalError,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem ships_sq_le (R : Retail) (u v : R.Process L) (k : ℕ) :
    (∑ i, |R.ships (R.differences u v k) i|^2) ≤ R.totalError u v k ^ 2 := by
  simp only [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (R.ships_sum_le u v k) (R.totalError_nn u v k))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (R.ships_le_total u v k i) (abs_nonneg _)

def linearCharge (R : Retail) (h : ℝ) (x : R.Pair L) (d : R.Out) : ℝ :=
  (-h)*d 0 - ∑ i, deriv (R.Gi i) (R.u i h - x.2.1 i) * R.ships d i

theorem stage_upper (h : ℝ) (u v : R.Process L) (k : ℕ) (hK : 0 ≤ K)
    (hk : ∀ i, ∀ x y : ℝ, |deriv (R.Gi i) x - deriv (R.Gi i) y| ≤ K * |x-y|) :
    R.cost h (v k).1.1 (v k).1.2 - R.cost h (u k).1.1 (u k).1.2 ≤
      R.linearCharge h (u k).1 (R.differences u v k) + K * R.totalError u v k ^ 2 := by
  let d := R.differences u v k
  have hl (i : Fin R.n) :
      R.Gi i (R.u i h - (v k).1.2.1 i) - R.Gi i (R.u i h - (u k).1.2.1 i) ≤
        -(deriv (R.Gi i) (R.u i h - (u k).1.2.1 i) * R.ships d i) + K * |R.ships d i|^2 := by
    have he : R.u i h - (v k).1.2.1 i = R.u i h - (u k).1.2.1 i - R.ships d i := by
      rw [show d = _ from R.diff_at _ _ _,R.ships_pack,Pi.sub_apply]; ring
    rw [he]
    exact R.charge_remainder i (hk i) _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum] at hs
  have hb : R.differences u v k 0 = R.out (u k).1 0 - R.out (v k).1 0 := by simp
  rw [R.cost_out,R.cost_out,linearCharge,hb]
  have he := mul_le_mul_of_nonneg_left (R.ships_sq_le u v k) hK
  unfold d at hs
  linarith

theorem path_upper (h : ℝ) (u v : R.Process L) (n : ℕ) (hK : 0 ≤ K)
    (hk : ∀ i, ∀ x y : ℝ, |deriv (R.Gi i) x - deriv (R.Gi i) y| ≤ K * |x-y|) :
    R.pathSum h v n - R.pathSum h u n ≤
      R.linearTerm h u v n + K * ∑ k ∈ Finset.range n, R.totalError u v k ^ 2 := by
  rw [pathSum,pathSum,← Finset.sum_sub_distrib,linearTerm,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => stage_upper h u v k hK hk

end OWMR.Retail
