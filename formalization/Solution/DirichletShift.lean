module

public import Solution.DirichletMass

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

namespace Dirichlet

variable {I : Type} [Fintype I]

def size (p : I → ℝ) : ℝ := (∑ i, p i) + 2

def mass (c p : I → ℝ) (r : ℝ) : ℝ := r ^ (size p - 1) * factor c p 2

theorem mass_pos {c p : I → ℝ} (hc : ∀ i, 0 < c i) (hp : ∀ i, 0 < p i)
    {r : ℝ} (hr : 0 < r) : 0 < mass c p r :=
  mul_pos (Real.rpow_pos_of_pos hr _) (factor_pos hc hp (by norm_num))

variable [DecidableEq I]

def bump (p : I → ℝ) (i : I) := Function.update p i (p i+1)

omit [Fintype I] in
theorem bump_pos {p : I → ℝ} (hp : ∀ i, 0 < p i) (i j : I) : 0 < bump p i j := by
  by_cases h : j = i
  · simpa [bump,h] using add_pos (hp i) zero_lt_one
  · simpa [bump,h] using hp j

theorem size_bump (p : I → ℝ) (i : I) : size (bump p i) = size p + 1 := by
  unfold size bump
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ p (Finset.mem_univ i)]
  ring

theorem prod_bump (p : I → ℝ) (i : I) (f : I → ℝ → ℝ) (a : ℝ)
    (h : f i (p i + 1) = a * f i (p i)) :
    (∏ j, f j (bump p i j)) = a * ∏ j, f j (p j) := by
  rw [← Finset.mul_prod_erase _ (fun j => f j (bump p i j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => f j (p j)) (Finset.mem_univ i)]
  rw [bump, Function.update_self, h, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    simp [(Finset.mem_erase.mp hj).1]

theorem mass_bump (c p : I → ℝ) (hp : ∀ j, 0 < p j) (i : I) {r : ℝ} (hr : 0 < r) :
    mass c (bump p i) r = r * p i / size p * mass c p r := by
  have he := prod_bump p i (fun j y => c j * Real.Gamma y) (p i)
    (by rw [Real.Gamma_add_one (hp i).ne']; ring)
  have hs : 0 < size p := size_pos hp (by norm_num)
  unfold mass factor
  rw [he]
  change _ * (_ / Real.Gamma (size (bump p i))) = _ * (_ * (_ / Real.Gamma (size p)))
  rw [size_bump, Real.Gamma_add_one hs.ne',
    show size p + 1 - 1 = size p - 1 + 1 by ring,
    Real.rpow_add_one hr.ne']
  rw [div_mul_eq_div_div]
  ring

theorem kernel_bump (c p : I → ℝ) (i : I) (r : ℝ) (x : I → ℝ) :
    kernel c (bump p i) 2 r x = ENNReal.ofReal (x i) * kernel c p 2 r x := by
  by_cases hx : x ∈ region r
  · have h := hx.1 i
    have he := prod_bump p i (fun j y => c j * x j ^ (y-1)) (x i) (by
      rw [show p i + 1 - 1 = p i - 1 + 1 by ring, Real.rpow_add_one h.ne']
      ring)
    rw [kernel, kernel, indicator_of_mem hx, indicator_of_mem hx, he,
      ← ENNReal.ofReal_mul h.le]
    congr 1
    ring
  · simp [kernel,hx]

end Dirichlet
end OWMR.Retail
