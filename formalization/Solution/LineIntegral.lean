module

public import Solution.Resample

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


variable {a b p q r : ℝ} {f g : ℝ → ℝ}

theorem interval_young (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (r : ℝ) :
    2*r*(∫ x in a..b, g x) ≤ (b-a)*r^2 + ∫ x in a..b, g x^2 := by
  have h₂ : IntervalIntegrable (fun x => g x^2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have he := intervalIntegral.integral_mono_on hab
    (((hg.intervalIntegrable_of_Icc hab).const_mul (2*r)))
    ((intervalIntegrable_const (c := r^2)).add h₂)
    (fun x _ => by nlinarith [sq_nonneg (r-g x)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const h₂,
    intervalIntegral.integral_const,smul_eq_mul] at he
  exact he

theorem line_integral (hab : a < b)
    (he : ∀ x ∈ Icc a b, g x = f (p + (q-p)*((x-a)/(b-a)))) :
    (∫ t in p..q, f t) = (q-p)/(b-a) * ∫ x in a..b, g x := by
  let c := (q-p)/(b-a)
  have hp := sub_pos.mpr hab
  have hc : (∫ x in a..b, g x) = ∫ x in a..b, f (c*x+(p-c*a)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro x hx
    rw [he x hx]
    congr 1
    unfold c
    ring
  have hu : c*a+(p-c*a) = p := by ring
  have hv : c*b+(p-c*a) = q := by unfold c; field_simp; ring
  rw [hc,← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_add]
  exact (by rw [hu,hv] : (∫ x in p..q, f x) = ∫ x in c*a+(p-c*a)..c*b+(p-c*a), f x)

theorem line_young (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hr : 0 ≤ r)
    (he : ∀ x ∈ Icc a b, g x = f (p + (q-p)*((x-a)/(b-a)))) :
    2*r*|∫ t in p..q, f t| ≤ r^2*(|q-p|^2/(b-a)) + ∫ x in a..b, g x^2 := by
  have hp := sub_pos.mpr hab
  rw [line_integral hab he,← abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr)]
  rw [← abs_mul,← mul_assoc]
  apply abs_le.mpr
  let c := 2*r*((q-p)/(b-a))
  have hk : (b-a)*(c/2)^2 = r^2*(|q-p|^2/(b-a)) := by
    unfold c
    rw [sq_abs]
    field_simp
  rw [← hk]
  constructor
  · have ht := interval_young hab.le hg (-(c/2))
    rw [neg_sq] at ht
    change _ ≤ c * _
    linarith
  · have ht := interval_young hab.le hg (c/2)
    change c * _ ≤ _
    linarith

end OWMR.Retail
