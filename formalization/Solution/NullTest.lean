module

public import Solution.Mass

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


def thin (S : Set ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  thickenedIndicator (show 0 < 1/((n:ℝ)+1) by positivity) S x

theorem thin_cont (S : Set ℝ) (n : ℕ) : Continuous (thin S n) :=
  NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous

theorem thin_mem (S : Set ℝ) (n : ℕ) (x : ℝ) : thin S n x ∈ Icc 0 1 :=
  ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (thickenedIndicator_le_one _ S x)⟩

theorem thin_lim {S : Set ℝ} (hs : IsClosed S) (x : ℝ) :
    Tendsto (fun n => thin S n x) atTop (𝓝 (S.indicator (fun _ => (1:ℝ)) x)) := by
  have ht := thickenedIndicator_tendsto_indicator_closure
    (fun n : ℕ => show 0 < 1/((n:ℝ)+1) by positivity) tendsto_one_div_add_atTop_nhds_zero_nat S
  rw [hs.closure_eq] at ht
  have hu := NNReal.tendsto_coe.mpr (tendsto_pi_nhds.mp ht x)
  by_cases hx : x ∈ S <;> simpa [thin,hx] using hu

theorem thin_integral (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Set ℝ} (hs : IsClosed S) :
    Tendsto (fun n => ∫ x, thin S n x ∂μ) atTop (𝓝 (μ.real S)) := by
  rw [← integral_indicator_one hs.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (thin_cont S n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall (thin_lim hs))
  rw [Real.norm_eq_abs,abs_of_nonneg (thin_mem S n x).1]
  exact (thin_mem S n x).2

theorem thin_null {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {g : Ω → ℝ} (hg : Measurable g) {S : Set ℝ} (hs : IsClosed S)
    (hn : ν (g ⁻¹' S) = 0) :
    Tendsto (fun n => ∫ ω, thin S n (g ω)^2 ∂ν) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := ν)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (((thin_cont S n).measurable.comp hg).pow_const _).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ (thin_mem S n (g ω)).1 (thin_mem S n (g ω)).2 2
  have he : ∀ᵐ ω ∂ν, g ω ∉ S := by
    rw [ae_iff]
    simp only [not_not]
    exact hn
  filter_upwards [he] with ω ho
  simpa only [indicator_of_notMem ho,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (thin_lim hs (g ω)).pow 2

end OWMR.Retail
