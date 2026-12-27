module

public import Solution.Normalize

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Dirichlet
variable (R : Retail) {L : ℕ} {c p : R.Vec}

theorem table_bump (c p : R.Entry L → ℝ) (a : R.Entry L) :
    ∀ᵐ x ∂volume.restrict (R.simplex L),
      R.tableWeight c p x * x a.1 a.2 = R.tableWeight c (bump p a) x := by
  filter_upwards [R.simplex_ae L] with x hx
  have he := prod_bump p a (fun j y => c j * x j.1 j.2 ^ (y-1)) (x a.1 a.2) (by
    rw [show p a + 1 - 1 = p a - 1 + 1 by ring, Real.rpow_add_one (hx.2 a.1 a.2).ne']
    ring)
  rw [tableWeight,tableWeight,he]
  ring

theorem mean_entry (hc : R.Powers c p) (j : Fin L) (i : Fin R.n) :
    (∫ x, x j i ∂R.normalized c p L) = R.d * p i / R.shape p L := by
  let C := R.repeatRows L c
  let P := R.repeatRows L p
  have hC : ∀ a, 0 < C a := R.repeat_positive (fun i => (hc i).1) L
  have hP : ∀ a, 0 < P a := R.repeat_positive (fun i => (hc i).2) L
  rw [R.normalized_integral hc, ← R.repeat_weight, integral_congr_ae (R.table_bump C P (j,i)),
    R.table_integral hC (bump_pos hP _), mass_bump _ _ hP _ R.d_pos]
  unfold C P
  rw [R.repeat_mass, mul_div_cancel_right₀ _ (R.scale_pos hc L).ne']
  exact congrArg (fun t => R.d * p i / t) (R.repeat_size p L)

theorem integral_entry_pair (hc : R.Powers c p) (j k : Fin L) (i : Fin R.n) :
    (∫ x, x j i * x k i ∂R.normalized c p L) =
      R.d^2 * p i * (p i + if k = j then 1 else 0) / (R.shape p L * (R.shape p L+1)) := by
  let C := R.repeatRows L c
  let P := R.repeatRows L p
  have hC : ∀ a, 0 < C a := R.repeat_positive (fun i => (hc i).1) L
  have hP : ∀ a, 0 < P a := R.repeat_positive (fun i => (hc i).2) L
  have he : ∀ᵐ x ∂volume.restrict (R.simplex L),
      R.tableWeight C P x * (x j i * x k i) =
        R.tableWeight C (bump (bump P (j,i)) (k,i)) x := by
    filter_upwards [R.table_bump C P (j,i), R.table_bump C (bump P (j,i)) (k,i)]
      with x h g
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * x k i) h).trans g)
  have hk : bump P (j,i) (k,i) = p i + if k = j then 1 else 0 := by
    by_cases h : k = j <;> simp [bump,h,P,repeatRows]
  rw [R.normalized_integral hc, ← R.repeat_weight, integral_congr_ae he,
    R.table_integral hC (bump_pos (bump_pos hP _) _), mass_bump _ _ (bump_pos hP _) _ R.d_pos,
    mass_bump _ _ hP _ R.d_pos, hk, size_bump, ← mul_assoc]
  unfold C P
  rw [R.repeat_mass,R.repeat_size,mul_div_cancel_right₀ _ (R.scale_pos hc L).ne']
  unfold repeatRows
  rw [div_mul_eq_div_div]
  ring

theorem integrable_entry (hc : R.Powers c p) (j : Fin L) (i : Fin R.n) :
    Integrable (fun x => x j i) (R.normalized c p L) := by
  apply Integrable.of_integral_ne_zero
  rw [R.mean_entry hc]
  exact (div_pos (mul_pos R.d_pos (hc i).2) (R.shape_pos hc L)).ne'

theorem integrable_entry_pair (hc : R.Powers c p) (j k : Fin L) (i : Fin R.n) :
    Integrable (fun x => x j i * x k i) (R.normalized c p L) := by
  apply Integrable.of_integral_ne_zero
  rw [R.integral_entry_pair hc]
  have := R.d_pos
  have := (hc i).2
  have := R.shape_pos hc L
  split_ifs <;> exact ne_of_gt (by positivity)

end OWMR.Retail
