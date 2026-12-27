module

public import Solution.Markov
public import Obligations.Supplement
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Asymptotics


theorem log_expansion {β : ℝ} {q : ℝ → ℝ}
    (h : (fun x => q x - 1 - β*x) =o[𝓝[>] 0] id) :
    Tendsto q (𝓝[>] 0) (𝓝 1) ∧ (fun x => Real.log (q x) - β*x) =o[𝓝[>] 0] id := by
  have hO : (fun x => q x - 1) =O[𝓝[>] 0] id := by
    simpa using h.isBigO.add ((isBigO_refl id (𝓝[>] (0 : ℝ))).const_mul_left β)
  have hq : Tendsto q (𝓝[>] 0) (𝓝 1) := by
    simpa using (hO.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).add_const 1
  have he := ((hasDerivAt_iff_isLittleO.mp
    (Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0))).comp_tendsto hq).trans_isBigO hO
  refine ⟨hq, (he.add h).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl⟩
  simp only [Function.comp_apply,Real.log_one,inv_one,smul_eq_mul]
  ring

theorem log_control {I : Type} [Finite I] {q : I → ℝ → ℝ} {β : I → ℝ}
    (h : ∀ i, (fun x => q i x - 1 - β i*x) =o[𝓝[>] 0] id) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, |Real.log (q i x) - β i*x| ≤ ε*x := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [self_mem_nhdsWithin, (log_expansion (h i)).2.bound he] with x hx hx'
  simpa only [Real.norm_eq_abs, id, abs_of_pos (show 0 < x from hx)] using hx'

theorem ratio_shrink {I : Type} [Finite I] {q : I → ℝ → ℝ} {β : I → ℝ}
    (h : ∀ i, (fun x => q i x - 1 - β i*x) =o[𝓝[>] 0] id) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η ∈ Ioc 0 δ, ∀ i, ∀ x ∈ Ioc 0 η, |Real.log (q i x) - β i*x| ≤ ε*x := by
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (log_control h he)
  exact ⟨min u δ, ⟨lt_min hu hδ, min_le_right _ _⟩,
    fun i x hx => hsub ⟨hx.1,hx.2.trans (min_le_left _ _)⟩ i⟩

theorem measurable_ratio {c p δ : ℝ} {μ : Measure ℝ} {q : ℝ → ℝ} (hc : 0 < c)
    (h : DensityOn μ (Ioc 0 δ) (fun x => c * x ^ (p-1) * q x)) :
    Measurable ((Ioc 0 δ).indicator q) := by
  have he : (Ioc 0 δ).indicator q =
      fun x => (Ioc 0 δ).indicator (fun y => c * y ^ (p-1) * q y) x / (c * x ^ (p-1)) := by
    ext x
    by_cases hx : x ∈ Ioc 0 δ
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_div_cancel_left₀ _
        (mul_pos hc (Real.rpow_pos_of_pos hx.1 _)).ne']
    · simp [hx]
  rw [he]
  exact h.1.div (by fun_prop)

end OWMR.Retail
