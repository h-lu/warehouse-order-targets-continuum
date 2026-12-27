module

public import Solution.Moments

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {c p : R.Vec} {L : ℕ}

theorem integrable_row (hc : R.Powers c p) (i : Fin R.n) (L : ℕ) :
    Integrable (R.row i L) (R.normalized c p L) :=
  integrable_finsetSum _ fun j _ => R.integrable_entry hc j i

theorem mean_row (hc : R.Powers c p) (i : Fin R.n) (L : ℕ) :
    (∫ x, R.row i L x ∂R.normalized c p L) = R.d * L * p i / R.shape p L := by
  unfold row
  rw [integral_finsetSum _ (fun j _ => R.integrable_entry hc j i)]
  simp [R.mean_entry hc]
  ring

theorem row_sq (i : Fin R.n) (L : ℕ) (x : Fin L → R.Vec) :
    R.row i L x ^ 2 = ∑ j, ∑ k, x j i * x k i := by
  simp only [row,sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem integrable_row_sq (hc : R.Powers c p) (i : Fin R.n) (L : ℕ) :
    Integrable (fun x => R.row i L x ^ 2) (R.normalized c p L) := by
  simp_rw [R.row_sq]
  exact integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => R.integrable_entry_pair hc j k i

theorem mean_row_sq (hc : R.Powers c p) (i : Fin R.n) (L : ℕ) :
    (∫ x, R.row i L x ^ 2 ∂R.normalized c p L) =
      R.d^2 * L * p i * (L * p i + 1) / (R.shape p L * (R.shape p L + 1)) := by
  simp_rw [R.row_sq]
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ fun k _ => R.integrable_entry_pair hc j k i)]
  have h (j : Fin L) :
      (∫ x, ∑ k, x j i * x k i ∂R.normalized c p L) =
        R.d^2 * p i * (L * p i + 1) / (R.shape p L * (R.shape p L + 1)) := by
    rw [integral_finsetSum _ (fun k _ => R.integrable_entry_pair hc j k i)]
    simp [R.integral_entry_pair hc, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_add_distrib]
  simp [h]
  ring

theorem mean_squareSum (hc : R.Powers c p) (L : ℕ) :
    Integrable (R.squareSum L) (R.normalized c p L) ∧
    (∫ x, R.squareSum L x ∂R.normalized c p L) =
      R.d^2 * L * (∑ i, p i * (p i+1)) / (R.shape p L * (R.shape p L+1)) := by
  unfold squareSum
  simp only [sq]
  have h (j : Fin L) := integrable_finsetSum Finset.univ
    (fun i _ => R.integrable_entry_pair hc j j i)
  refine ⟨integrable_finsetSum _ fun j _ => h j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => h j)]
  simp_rw [integral_finsetSum _ (fun i _ => R.integrable_entry_pair hc _ _ i),
    R.integral_entry_pair hc]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
  ring

end OWMR.Retail
