module

public import Solution.Concentrates

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {ν : (L : ℕ) → Measure (Fin L → R.Vec)}
  {f : (L : ℕ) → (Fin L → R.Vec) → ℝ} {a b : ℝ}

theorem estimate_mean {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (hi : Integrable g μ) (hg : ∀ᵐ x ∂μ, g x ∈ Icc 0 b)
    (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    dist (∫ x, g x ∂μ) a ≤ ε + (b+|a|) * μ.real {x | ε ≤ |g x-a|} := by
  let s := {x | ε ≤ |g x-a|}
  let t := toMeasurable μ s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have heq : μ.real s = μ.real t := by simp [measureReal_def,t]
  have hu (x) : x ∈ s → x ∈ t := fun hx => subset_toMeasurable μ s hx
  have h : (∫ x, g x - a ∂μ) = (∫ x, g x ∂μ) - a := by
    simp [integral_sub hi (integrable_const a)]
  rw [dist_eq_norm, ← h, heq, mul_comm _ (μ.real t), ← smul_eq_mul,
    ← integral_indicator_const _ ht]
  have hc : ε = (∫ _ : X, ε ∂μ) := by simp
  nth_rw 1 [hc]
  rw [← integral_add (integrable_const _) ((integrable_const _).indicator ht)]
  refine norm_integral_le_of_norm_le ((integrable_const _).add
    ((integrable_const _).indicator ht)) ?_
  filter_upwards [hg] with x hx
  simp only [Real.norm_eq_abs]
  by_cases hx' : x ∈ t
  · rw [indicator_of_mem hx']
    exact (abs_sub (g x) a).trans (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
  · rw [indicator_of_notMem hx', add_zero]
    exact le_of_lt (lt_of_not_ge (mt (hu x) hx'))

theorem Concentrates.mean [∀ L, IsProbabilityMeasure (ν L)]
    (hf : R.Concentrates ν f a) (hi : ∀ L, Integrable (f L) (ν L))
    (hb : ∀ᶠ L in atTop, ∀ᵐ x ∂ν L, f L x ∈ Icc 0 b) :
    Tendsto (fun L => ∫ x, f L x ∂ν L) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hf _ (half_pos he))).const_mul (b+|a|)
  rw [ENNReal.toReal_zero, mul_zero] at ht
  filter_upwards [hb,ht.eventually (gt_mem_nhds (half_pos he))] with L hL hu
  exact (estimate_mean (hi L) hL a (half_pos he)).trans_lt
    ((add_lt_add_right hu _).trans_eq (add_halves ε))

end OWMR.Retail
