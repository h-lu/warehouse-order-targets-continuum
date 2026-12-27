module

public import Solution.Simplex

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {c p : R.Vec}

theorem rows_pos (hc : R.Powers c p) : 0 < ∑ i, p i := by
  let _ := R.index_exists
  exact Finset.sum_pos (fun i _ => (hc i).2) Finset.univ_nonempty

theorem shape_top (hc : R.Powers c p) :
    Tendsto (fun L => R.shape p L + 1) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop.atTop_mul_const (R.rows_pos hc)
  exact tendsto_atTop_mono (fun L => by unfold shape; linarith) h

theorem shape_ratio (hc : R.Powers c p) :
    Tendsto (fun L : ℕ => L / R.shape p L) atTop (𝓝 ((∑ i, p i)⁻¹)) := by
  have h : Tendsto (fun L : ℕ => (∑ i, p i) + 2 / (L : ℝ)) atTop (𝓝 (∑ i, p i)) := by
    simpa using (tendsto_const_nhds (x := ∑ i, p i)).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine (h.inv₀ (R.rows_pos hc).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  change ((∑ i, p i) + 2 / (L : ℝ))⁻¹ = L / R.shape p L
  conv_rhs => rw [← inv_div, shape, add_div, mul_div_cancel_left₀ _ hl.ne']

theorem mean_row_limit (hc : R.Powers c p) (i : Fin R.n) :
    Tendsto (fun L : ℕ => R.d * L * p i / R.shape p L) atTop
      (𝓝 (R.d * p i / (∑ k, p k))) := by
  rw [div_eq_mul_inv]
  exact ((R.shape_ratio hc).const_mul (R.d * p i)).congr
    fun L => by ring

theorem var_limit (hc : R.Powers c p) (i : Fin R.n) :
    Tendsto (fun L : ℕ =>
      ∫ x, (R.row i L x - R.d * L * p i / R.shape p L)^2 ∂R.normalized c p L)
        atTop (𝓝 0) := by
  have h := (R.shape_ratio hc).mul_const (p i)
  have ht := ((h.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub h)).const_mul (R.d^2)).div_atTop
    (R.shape_top hc)
  refine ht.congr fun L => ?_
  rw [(R.variance_row hc i L).2]
  have ha := R.shape_pos hc L
  have hb := add_pos ha zero_lt_one
  field_simp

theorem squares_limit (hc : R.Powers c p) :
    Tendsto (fun L => ∫ x, R.squareSum L x ∂R.normalized c p L) atTop (𝓝 0) := by
  have ht := ((R.shape_ratio hc).const_mul
    (R.d^2 * ∑ i, p i * (p i+1))).div_atTop (R.shape_top hc)
  refine ht.congr fun L => ?_
  rw [(R.mean_squareSum hc L).2, div_mul_eq_div_div]
  ring

end OWMR.Retail
