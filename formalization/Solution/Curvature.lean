module

public import Solution.QuadraticGap

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}

theorem trunc_nonneg (x : ℝ) : 0 ≤ trunc x := le_min zero_le_one (abs_nonneg _)
theorem trunc_le (x : ℝ) : trunc x ≤ 1 := min_le_left _ _
theorem trunc_abs (x : ℝ) : trunc x ≤ |x| := min_le_right _ _
theorem trunc_sq (x : ℝ) : trunc x ^ 2 ≤ trunc x := by
  rw [sq]
  exact mul_le_of_le_one_right (trunc_nonneg x) (trunc_le x)

theorem midGap_truncated {g : ℝ → ℝ} {b ε a y : ℝ} (hd : Differentiable ℝ g)
    (hm : Monotone (deriv g)) (he : 0 < ε)
    (hb : ∀ x ∈ Icc (ε/2) (a-ε/2), b ≤ deriv (deriv g) x ∧ DifferentiableAt ℝ (deriv g) x)
    (hy : y ∈ Icc ε (a-ε)) (z : ℝ) :
    (b/8 * (min 1 (ε/2))^2) * trunc (y-z)^2 ≤ midGap g y z := by
  let δ := min 1 (ε/2)
  let r := δ * trunc (y-z)
  have hδ : 0 < δ := lt_min one_pos (half_pos he)
  have hr : 0 ≤ r := mul_nonneg hδ.le (trunc_nonneg _)
  have hs : r ≤ ε/2 := (mul_le_of_le_one_right hδ.le (trunc_le _)).trans (min_le_right _ _)
  have ht : r ≤ |y-z| := (mul_le_of_le_one_left (trunc_nonneg _) (min_le_left (1:ℝ) (ε/2))).trans
    (trunc_abs _)
  have hy' : y ∈ Icc (ε/2) (a-ε/2) := by constructor <;> linarith [hy.1,hy.2]
  rw [mul_assoc,← mul_pow]
  change b/8 * r^2 ≤ _
  rcases le_total y z with hl|hl
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)] at ht
    have h₁ : y+r ∈ Icc (ε/2) (a-ε/2) := by constructor <;> linarith [hy.1,hy.2]
    have h₂ := midGap_local hd (convex_Icc _ _) hb hy' h₁
    rw [show y-(y+r) = -r by ring,neg_sq] at h₂
    exact h₂.trans (midGap_right hd hm y (le_add_of_nonneg_right hr) hl (by linarith))
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at ht
    have h₁ : y-r ∈ Icc (ε/2) (a-ε/2) := by constructor <;> linarith [hy.1,hy.2]
    have h₂ := midGap_local hd (convex_Icc _ _) hb hy' h₁
    rw [sub_sub_cancel] at h₂
    exact h₂.trans (midGap_left hd hm y hl (sub_le_self _ hr) (by linarith))

theorem curvature_proof (R : Retail) : R.curvatureGoal := by
  intro H
  refine ⟨H.common_lip,fun i => ?_,fun L h C G => ?_⟩
  · obtain ⟨_,f,_,hd,hc,_,hp,he⟩ := H.slopes i
    exact ⟨f,hd.mono measurableSet_Ioo (subset_univ _),hc.continuousOn,
      fun x hx => ⟨hp _ hx,he x⟩⟩
  · obtain ⟨ε,he,ht⟩ := G.margin
    obtain ⟨s,hs⟩ := G.near.nonempty
    have h₀ (i) : ε/2 ≤ R.endpoint i - ε/2 := by linarith [(ht s hs i).1,(ht s hs i).2]
    obtain ⟨b,hb,hm⟩ := H.second_bound (half_pos he) h₀
    refine ⟨b/8 * (min 1 (ε/2))^2,by positivity,fun x hx i z => ?_⟩
    exact midGap_truncated (R.diff_Gi i) (R.deriv_Gi_mono i) he (hm i) (ht x hx i) z

end OWMR.Retail
