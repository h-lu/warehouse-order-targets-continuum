module

public import Solution.Concentration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem DensityOn.mono {μ : Measure ℝ} {s t : Set ℝ} {f : ℝ → ℝ}
    (hd : DensityOn μ s f) (ht : MeasurableSet t) (hst : t ⊆ s) : DensityOn μ t f := by
  refine ⟨?_, fun x hx => hd.2.1 x (hst hx), ?_⟩
  · simpa only [indicator_indicator, inter_eq_self_of_subset_left hst] using
      hd.1.indicator ht
  · have h := congrArg (fun ν : Measure ℝ => ν.restrict t) hd.2.2
    rwa [restrict_withDensity ht, Measure.restrict_restrict ht, Measure.restrict_restrict ht,
      inter_eq_self_of_subset_left hst] at h

theorem DensityOn.real_eq_integral {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hd : DensityOn μ s f) (hs : MeasurableSet s) : μ.real s = ∫ y in s, f y := by
  have ha : AEStronglyMeasurable f (volume.restrict s) :=
    (hd.1.aestronglyMeasurable).congr ((ae_restrict_mem hs).mono
      fun _ hy => indicator_of_mem hy _)
  have he := congrArg (fun ν : Measure ℝ => ν univ) hd.2.2
  rw [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at he
  rw [measureReal_def, he, integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem hs).mono fun y hy => hd.2.1 y hy) ha]

theorem cdf_sub {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ} {f : ℝ → ℝ}
    (hd : DensityOn μ s f) {x y : ℝ} (hle : x ≤ y) (hs : Ioc x y ⊆ s) :
    μ.real (Iic y) - μ.real (Iic x) = ∫ t in x..y, f t := by
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr hle) measurableSet_Iic, Iic_sdiff_Iic,
    intervalIntegral.integral_of_le hle]
  exact (hd.mono measurableSet_Ioc hs).real_eq_integral measurableSet_Ioc

theorem cdf_deriv {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {f : ℝ → ℝ}
    (hd : DensityOn μ (Ioo a b) f) (hc : ContinuousOn f (Ioo a b))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => μ.real (Iic y)) (f x) x := by
  have hf := intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  apply (hf.add_const (μ.real (Iic x))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [← sub_eq_iff_eq_add]
  rcases le_total x y with h|h
  · exact cdf_sub hd h fun _ ht => ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩
  · rw [intervalIntegral.integral_symm, ← cdf_sub hd h
      (fun _ ht => ⟨hy.1.trans ht.1, ht.2.trans_lt hx.2⟩)]
    ring

/-- A local derivative formula with continuous positive values. -/
def PositiveSlope (g v : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, HasDerivAt g (v y) y ∧ 0 < v y ∧ ContinuousAt v y

theorem PositiveSlope.inverse {g v u : ℝ → ℝ} {x : ℝ}
    (h : PositiveSlope g v (u x))
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt u y) (he : ∀ᶠ y in 𝓝 x, g (u y) = y) :
    PositiveSlope u (fun y => (v (u y))⁻¹) x := by
  filter_upwards [hc, hc.self_of_nhds.eventually h, eventually_eventually_nhds.mpr he]
    with y hcy hy hey
  exact ⟨HasDerivAt.of_local_left_inverse hcy hy.1 hy.2.1.ne' hey,
    inv_pos.mpr hy.2.1, (hy.2.2.comp hcy).inv₀ hy.2.1.ne'⟩

end OWMR.Retail
