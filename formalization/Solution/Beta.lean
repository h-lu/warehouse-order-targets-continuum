module

public import Solution.Outside

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem beta_real {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    (∫ x in Ioo 0 r, x ^ (a-1) * (r-x) ^ (b-1)) =
      r ^ (a+b-1) * Real.Gamma a * Real.Gamma b / Real.Gamma (a+b) := by
  apply Complex.ofReal_injective
  have h := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hr
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  rw [← integral_complex_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_cpow hr.le, Complex.ofReal_sub, Complex.ofReal_one]
  refine Eq.trans ?_ (h.trans (by ring))
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

theorem beta_slice_proof : betaSliceGoal := by
  intro a b r ha hb hr
  refine ⟨Integrable.of_integral_ne_zero ?_, beta_real ha hb hr⟩
  rw [beta_real ha hb hr]
  exact (div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr _)
    (Real.Gamma_pos_of_pos ha)) (Real.Gamma_pos_of_pos hb))
    (Real.Gamma_pos_of_pos (add_pos ha hb))).ne'

end OWMR.Retail
