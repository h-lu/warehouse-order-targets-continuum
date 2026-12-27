module

public import Solution.RetailSlopes

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {g : ℝ → ℝ} {y z b : ℝ} {I : Set ℝ}

def midGap (g : ℝ → ℝ) (y z : ℝ) := (g y + g z)/2 - g ((y+z)/2)

theorem midGap_deriv (hd : Differentiable ℝ g) (y z : ℝ) :
    HasDerivAt (midGap g y) ((deriv g z - deriv g ((y+z)/2))/2) z := by
  have hh := (((hd z).hasDerivAt.const_add (g y)).div_const 2).fun_sub
    (((hd ((y+z)/2)).hasDerivAt).comp z (((hasDerivAt_id' z).const_add y).div_const 2))
  exact (show (deriv g z - deriv g ((y+z)/2))/2 =
      deriv g z/2 - deriv g ((y+z)/2)*(1/2) by ring).symm ▸ hh

theorem midGap_right (hd : Differentiable ℝ g) (hm : Monotone (deriv g)) (y : ℝ) :
    MonotoneOn (midGap g y) (Ici y) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (continuous_iff_continuousAt.mpr (fun z => (midGap_deriv hd y z).continuousAt)).continuousOn
    (fun z _ => (midGap_deriv hd y z).hasDerivWithinAt)
  intro z hz
  have he : y ≤ z := interior_subset hz
  exact div_nonneg (sub_nonneg.mpr (hm (by linarith))) (by norm_num)

theorem midGap_left (hd : Differentiable ℝ g) (hm : Monotone (deriv g)) (y : ℝ) :
    AntitoneOn (midGap g y) (Iic y) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _)
    (continuous_iff_continuousAt.mpr (fun z => (midGap_deriv hd y z).continuousAt)).continuousOn
    (fun z _ => (midGap_deriv hd y z).hasDerivWithinAt)
  intro z hz
  have he : z ≤ y := interior_subset hz
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm (by linarith))) (by norm_num)

theorem midGap_local (hd : Differentiable ℝ g) (hc : Convex ℝ I)
    (hb : ∀ x ∈ I, b ≤ deriv (deriv g) x ∧ DifferentiableAt ℝ (deriv g) x)
    (hy : y ∈ I) (hz : z ∈ I) : b/8 * (y-z)^2 ≤ midGap g y z := by
  let f := fun x => g x - b/2*x^2
  have hf (x) : HasDerivAt f (deriv g x - b*x) x := by
    have h := (hd x).hasDerivAt.fun_sub ((hasDerivAt_pow 2 x).const_mul (b/2))
    convert h using 1
    norm_num
    ring
  have h₁ : deriv f = fun x => deriv g x - b*x := funext fun x => (hf x).deriv
  have h₂ (x) (hx : x ∈ I) : HasDerivAt (deriv f) (deriv (deriv g) x - b) x := by
    rw [h₁]
    simpa using ((hb x hx).2.hasDerivAt.fun_sub ((hasDerivAt_id' x).const_mul b))
  have hg := convexOn_of_deriv2_nonneg (f := f) hc
    (continuous_iff_continuousAt.mpr (fun z => (hf z).continuousAt)).continuousOn
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx => (h₂ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (sub_nonneg.mpr (hb x (interior_subset hx)).1).trans_eq (h₂ x (interior_subset hx)).deriv.symm)
  have h := hg.2 hy hz (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*y+1/2*z = (y+z)/2 by ring,f] at h
  unfold midGap
  linarith

end OWMR.Retail
