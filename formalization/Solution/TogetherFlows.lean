module

public import Solution.Together

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

def massNeg (R : Retail) (d : R.Out) := ∑ i, max (-d i) 0

def flowBounds (R : Retail) (a r : R.Out) := a + R.pack 0 (R.ships r)

theorem massNeg_split (R : Retail) (d : R.Out) :
    R.massNeg d = max (-d 0) 0 + ∑ i, max (-R.ships d i) 0 := Fin.sum_univ_succ _

theorem massNeg_nonneg (R : Retail) (d : R.Out) : 0 ≤ R.massNeg d :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem abs_identity (R : Retail) (d : R.Out) :
    ∑ i, |d i| = 2 * R.massNeg d + ∑ i, d i := by
  rw [massNeg,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (d i) 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]; ring
  · rw [max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]; ring

namespace Together
variable (H : R.Together u v)
include H

theorem prev_total (k : ℕ) :
    ∑ i, R.differences u v ((k:ℤ)-1) i =
      R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)-1) := by
  cases k with
  | zero => rw [R.no_error _ _ (by omega)]; simp
  | succ k =>
    rw [Nat.cast_succ,add_sub_cancel_right,H.diff_sum]
    congr 1
    omega

theorem ships (k : ℕ) :
    R.ships (R.out (v k).1) = R.ships (R.out (u k).1) +
      R.ships (R.differences u v ((k:ℤ)-1)) - R.ships (R.differences u v k) := by
  rw [← H.retail,R.diff_at,R.ships_pack,R.ships_out,R.ships_out]
  abel

theorem incoming (k : ℕ) :
    R.onHand (u k).1.1 - R.onHand (v k).1.1 =
      R.differences u v ((k:ℤ)-1) 0 + R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)) -
        R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)-1) := by
  have he := H.prev_total k
  rw [R.sum_out,← H.retail] at he
  simp only [Pi.sub_apply,Finset.sum_sub_distrib] at he
  unfold onHand
  linarith [H.front k]

theorem abs_total (k : ℕ) : (∑ i, |R.differences u v k i|) =
    2 * R.negError u v k + R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)) := by
  rw [R.abs_identity,H.diff_sum]; rfl

theorem flow (k : ℕ) :
    R.out (v k).1 = R.flowBounds (R.out (u k).1) (R.differences u v ((k:ℤ)-1)) -
      R.differences u v k := by
  refine R.out_ext ?_ ?_
  · rw [flowBounds,Pi.sub_apply,Pi.add_apply,R.pack_zero,R.diff_at,R.pack_zero]
    ring
  · rw [H.ships]
    funext i
    simp only [flowBounds,R.ships_at,Pi.add_apply,Pi.sub_apply,R.pack_succ]

theorem bounds_sum (k : ℕ) :
    (∑ i, R.flowBounds (R.out (u k).1) (R.differences u v ((k:ℤ)-1)) i) =
      R.onHand (v k).1.1 + (R.front (v k).1.1 - R.front (u k).1.1) := by
  rw [← R.diff_total,← R.out_sum (v k).1,H.flow]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,sub_add_cancel]

end Together
end OWMR.Retail
