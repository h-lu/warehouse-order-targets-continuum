module

public import Solution.TableWeight

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Dirichlet
variable (R : Retail) {c p : R.Vec}

def repeatRows (L : ℕ) (v : R.Vec) (a : R.Entry L) := v a.2

theorem repeat_positive {v : R.Vec} (hv : ∀ i, 0 < v i) (L : ℕ) :
    ∀ a, 0 < R.repeatRows L v a := fun a => hv a.2

theorem repeat_size (p : R.Vec) (L : ℕ) : size (R.repeatRows L p) = R.shape p L := by
  simp [size,shape,Fintype.sum_prod_type,repeatRows]

theorem shape_pos (hc : R.Powers c p) (L : ℕ) : 0 < R.shape p L := by
  rw [← R.repeat_size]
  exact size_pos (R.repeat_positive (fun i => (hc i).2) L) (by norm_num)

theorem repeat_mass (c p : R.Vec) (L : ℕ) :
    mass (R.repeatRows L c) (R.repeatRows L p) R.d = R.simplexScale c p L := by
  rw [mass, R.repeat_size]
  simp [shape, factor, Fintype.sum_prod_type, Fintype.prod_prod_type,
    repeatRows, simplexScale]
  ring_nf

theorem repeat_weight (c p : R.Vec) (L : ℕ) :
    R.tableWeight (R.repeatRows L c) (R.repeatRows L p) = R.weight c p L := by
  ext x
  simp only [tableWeight, Fintype.prod_prod_type,repeatRows,weight]

theorem scale_pos (hc : R.Powers c p) (L : ℕ) : 0 < R.simplexScale c p L := by
  rw [← R.repeat_mass]
  exact mass_pos (R.repeat_positive (fun i => (hc i).1) L)
    (R.repeat_positive (fun i => (hc i).2) L) R.d_pos

@[fun_prop] theorem measurable_weight (c p : R.Vec) (L : ℕ) : Measurable (R.weight c p L) := by
  rw [← R.repeat_weight]
  exact R.measurable_tableWeight _ _

theorem weight_nonneg (hc : R.Powers c p) (L : ℕ) {x : Fin L → R.Vec}
    (hx : x ∈ R.simplex L) : 0 ≤ R.weight c p L x := by
  rw [← R.repeat_weight]
  exact R.table_nonneg (R.repeat_positive (fun i => (hc i).1) L) _ hx

theorem weight_integral (hc : R.Powers c p) (L : ℕ) :
    (∫ x in R.simplex L, R.weight c p L x) = R.simplexScale c p L := by
  rw [← R.repeat_weight, ← R.repeat_mass]
  exact R.table_integral (R.repeat_positive (fun i => (hc i).1) L)
    (R.repeat_positive (fun i => (hc i).2) L)

theorem weight_integrable (hc : R.Powers c p) (L : ℕ) :
    IntegrableOn (R.weight c p L) (R.simplex L) volume :=
  Integrable.of_integral_ne_zero (by rw [R.weight_integral hc]; exact (R.scale_pos hc L).ne')

theorem normalized_ae (c p : R.Vec) (L : ℕ) :
    ∀ᵐ x ∂R.normalized c p L, x ∈ R.simplex L ∧ ∀ j i, 0 < x j i :=
  (withDensity_absolutelyContinuous _ _).ae_le (R.simplex_ae L)

theorem normalized_integral (hc : R.Powers c p) (L : ℕ) (g : (Fin L → R.Vec) → ℝ) :
    (∫ x, g x ∂R.normalized c p L) =
      (∫ x in R.simplex L, R.weight c p L x * g x) / R.simplexScale c p L := by
  rw [normalized, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  filter_upwards [R.simplex_ae L] with x hx
  rw [ENNReal.toReal_ofReal (div_nonneg (R.weight_nonneg hc L hx.1) (R.scale_pos hc L).le),
    smul_eq_mul]
  ring

theorem normalized_prob (hc : R.Powers c p) (L : ℕ) : IsProbabilityMeasure (R.normalized c p L) := by
  have h := R.normalized_integral hc L (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, R.weight_integral hc,
    div_self (R.scale_pos hc L).ne', measureReal_def] at h
  constructor
  rwa [ENNReal.toReal_eq_one_iff] at h

end OWMR.Retail
