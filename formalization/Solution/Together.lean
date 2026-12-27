module

public import Solution.AdaptedPath

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

structure Together (R : Retail) {L : ℕ+} (u v : R.Process L) : Prop where
  start : (v 0).1.1 = (u 0).1.1
  left : ∀ k, (u (k+1)).1.1 = R.nextState (u k).1.1 (u k).1.2 (u k).2
  right : ∀ k, (v (k+1)).1.1 = R.nextState (v k).1.1 (v k).1.2 (u k).2

theorem Control.together (C : R.Control L) (J : ℕ) (s : R.State L) (D : ℕ → R.Vec) :
    R.Together (C.trajectory s D) (C.rounded J s D) := ⟨rfl,fun _ => rfl,fun _ => rfl⟩

theorem no_error (R : Retail) (u v : R.Process L) {i : ℤ} (hi : i < 0) :
    R.orderError u v i = 0 := ite_eq_right hi.not_ge

@[simp] theorem error_at (R : Retail) (u v : R.Process L) (k : ℕ) :
    R.orderError u v k = (v k).1.2.2 - (u k).1.2.2 := by simp [orderError]

@[simp] theorem diff_at (R : Retail) (u v : R.Process L) (k : ℕ) :
    R.differences u v k = R.pack (R.out (u k).1 0 - R.out (v k).1 0)
      ((v k).1.2.1 - (u k).1.2.1) := by simp [differences,pack]

@[simp] theorem diff_init (R : Retail) (u v : R.Process L) :
    R.differences u v (-1) = 0 := by simp [differences]

theorem diff_total (R : Retail) (u v : R.Process L) (k : ℕ) :
    ∑ i, R.differences u v k i = R.front (v k).1.1 - R.front (u k).1.1 := by
  rw [R.sum_out,R.diff_at,R.pack_zero,R.ships_pack,R.out_0,R.out_0]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  ring

namespace Together
variable (H : R.Together u v)
include H

theorem retail (k : ℕ) :
    (v k).1.1.1 - (u k).1.1.1 = R.ships (R.differences u v ((k:ℤ)-1)) := by
  cases k with
  | zero => simp [H.start,ships,Fin.tail_def]; rfl
  | succ k =>
    rw [H.left,H.right,Nat.cast_succ,add_sub_cancel_right,R.diff_at,R.ships_pack]
    exact add_sub_add_right_eq_sub _ _ _

theorem pipe (k : ℕ) (j : Fin (L:ℕ)) :
    (v k).1.1.2 j - (u k).1.1.2 j =
      R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)+(j.val:ℤ)) := by
  induction k generalizing j with
  | zero =>
    rw [H.start,sub_self,R.no_error _ _ (by omega)]
  | succ k ih =>
    rw [H.left,H.right]
    simp only [nextState,add_sub_add_right_eq_sub]
    by_cases hj : j.val+1 < (L:ℕ)
    · simp only [dite_eq_left hj]
      rw [ih ⟨_,hj⟩]
      congr 1
      dsimp only
      omega
    · simp only [dite_eq_right hj]
      rw [show ((k+1:ℕ):ℤ)-((L:ℕ):ℤ)+(j.val:ℤ) = (k:ℤ) by omega,R.error_at]

theorem front (k : ℕ) : R.front (v k).1.1 - R.front (u k).1.1 =
    R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)) := by
  simpa only [Retail.front,Nat.cast_zero,add_zero] using H.pipe k ⟨0,L.pos⟩

theorem back (k : ℕ) : R.back (v k).1.1 = R.back (u k).1.1 + R.orderError u v ((k:ℤ)-1) := by
  have ht := H.pipe k ⟨(L:ℕ)-1,by have := L.pos; omega⟩
  dsimp only at ht
  rw [show (k:ℤ)-((L:ℕ):ℤ)+(((L:ℕ)-1:ℕ):ℤ) = (k:ℤ)-1 by have := L.pos; omega] at ht
  exact (sub_eq_iff_eq_add'.mp ht)

theorem orders (k : ℕ) : R.quantity (v k).1 =
    R.quantity (u k).1 + R.orderError u v ((k:ℤ)-1) - R.orderError u v k := by
  rw [quantity,quantity,order,order,H.back,R.error_at]
  ring

theorem diff_sum (k : ℕ) :
    ∑ i, R.differences u v k i = R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)) :=
  (R.diff_total u v k).trans (H.front k)

end Together
end OWMR.Retail
