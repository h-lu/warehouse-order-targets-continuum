module

public import Solution.RetailDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}

theorem cdf_global {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ → ℝ}
    (hd : DensityOn μ univ p) (hc : Continuous p) (x : ℝ) :
    HasDerivAt (fun y => μ.real (Iic y)) (p x) x :=
  cdf_deriv (hd.mono measurableSet_Ioo (subset_univ _)) hc.continuousOn
    (show x ∈ Ioo (x-1) (x+1) by constructor <;> linarith)

namespace ClosedDensities
variable (H : R.ClosedDensities)
include H

theorem slopes (i : Fin R.n) :
    ∃ K f, 0 < K ∧ DensityOn (R.retailLaw i) univ f ∧ Continuous f ∧
      (∀ x, f x ∈ Icc 0 K) ∧ (∀ x ∈ Ioo 0 (R.endpoint i), 0 < f x) ∧
      ∀ x, HasDerivAt (deriv (R.Gi i)) ((R.H i + R.P i)*f x) x := by
  obtain ⟨K,f,hK,hd,hc,hb,hp⟩ := H.retail i
  refine ⟨K,f,hK,hd,hc,hb,hp,fun x => ?_⟩
  rw [funext (R.deriv_Gi i)]
  exact ((cdf_global hd hc x).const_mul _).sub_const _

theorem common_lip :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ∀ x y : ℝ,
      |deriv (R.Gi i) x - deriv (R.Gi i) y| ≤ K * |x-y| := by
  choose M f hm _ _ hb _ hd using H.slopes
  let k := fun i => (R.H i + R.P i) * M i
  have hp (i) := add_pos (R.positive i).2.1 (R.positive i).2.2
  have hk (i) : 0 < k i := mul_pos (hp i) (hm i)
  have := R.index_exists
  refine ⟨∑ i, k i,Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty,fun i x y => ?_⟩
  have ha (z) (_ : z ∈ (univ : Set ℝ)) : ‖deriv (deriv (R.Gi i)) z‖ ≤ ∑ j, k j := by
    rw [(hd i z).deriv,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp i).le (hb i z).1)]
    exact (mul_le_mul_of_nonneg_left (hb i z).2 (hp i).le).trans
      (Finset.single_le_sum (f := k) (fun j _ => (hk j).le) (Finset.mem_univ i))
  simpa only [Real.norm_eq_abs] using (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd i z).differentiableAt) ha (mem_univ y) (mem_univ x)

theorem second_cont (i : Fin R.n) : Continuous (deriv (deriv (R.Gi i))) := by
  obtain ⟨_,f,_,_,hc,_,_,hd⟩ := H.slopes i
  rw [show deriv (deriv (R.Gi i)) = fun x => (R.H i + R.P i) * f x from
    funext fun x => (hd x).deriv]
  exact continuous_const.mul hc

theorem second_bound {ε : ℝ} (he : 0 < ε) (hne : ∀ i, ε ≤ R.endpoint i - ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, ∀ x ∈ Icc ε (R.endpoint i - ε),
      b ≤ deriv (deriv (R.Gi i)) x ∧ DifferentiableAt ℝ (deriv (R.Gi i)) x := by
  have h (i) : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ Icc ε (R.endpoint i - ε),
      b ≤ deriv (deriv (R.Gi i)) x ∧ DifferentiableAt ℝ (deriv (R.Gi i)) x := by
    obtain ⟨_,f,_,_,_,_,hp,hd⟩ := H.slopes i
    obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hne i))
      (H.second_cont i).continuousOn
    refine ⟨_,?_,fun x hx => ⟨hm hx,(hd x).differentiableAt⟩⟩
    rw [(hd z).deriv]
    exact mul_pos (add_pos (R.positive i).2.1 (R.positive i).2.2)
      (hp z ⟨he.trans_le hz.1,hz.2.trans_lt (sub_lt_self _ he)⟩)
  choose b hb hbound using h
  obtain ⟨i,_,hi⟩ := R.min_index b
  exact ⟨_,hb i,fun j x hx => ⟨(hi j).trans (hbound j x hx).1,(hbound j x hx).2⟩⟩

end ClosedDensities
end OWMR.Retail
