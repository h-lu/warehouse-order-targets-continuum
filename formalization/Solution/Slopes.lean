module

public import Solution.Distribution

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem integrable_compact_ae {X E : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [T2Space X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {s : Set X} {f : X → E}
    (hs : IsCompact s) (hμ : ∀ᵐ x ∂μ, x ∈ s) (hf : ContinuousOn f s) :
    Integrable f μ := by
  have h := hf.integrableOn_compact (μ := μ) hs
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

theorem continuous_via_inverse {X : Type} [TopologicalSpace X]
    {S : Set X} {a b : ℝ} {f : ℝ → ℝ} {g : X → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hg : MapsTo g S (Icc a b)) (hc : ContinuousOn (f ∘ g) S) : ContinuousOn g S := by
  let e := (Icc a b).domRestrict f
  have he : Continuous e := continuousOn_iff_continuous_domRestrict.mp hf
  have hi' : Function.Injective e := fun x y h => Subtype.ext (hi x.2 y.2 h)
  let k : S → Icc a b := fun x => ⟨g x, hg x.2⟩
  have hk : Continuous k := (he.isClosedEmbedding hi').isEmbedding.continuous_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hc)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hk)

section ConvexSlopes
variable {f : ℝ → ℝ} {x a : ℝ}

theorem support_line (hf : ConvexOn ℝ univ f) (ha : HasDerivAt f a x) (y : ℝ) :
    f x + a * (y-x) ≤ f y := by
  rcases lt_trichotomy x y with h | rfl | h
  · have h1 := hf.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h ha
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at h1
    linarith
  · simp
  · have h1 := hf.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h ha
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at h1
    linarith

theorem deriv_of_support (ha : HasDerivAt f a x) {l : ℝ}
    (hl : ∀ y, f x + l * (y-x) ≤ f y) : a = l := by
  have hm : IsMinOn (fun y => f y - l*y) univ x := by
    intro y _
    change f x - l*x ≤ f y - l*y
    linarith [hl y]
  have hd := (hm.isLocalMin univ_mem).hasDerivAt_eq_zero
    (ha.sub ((hasDerivAt_id' x).const_mul l))
  simpa [sub_eq_zero] using hd

theorem convex_coercive (hf : ConvexOn ℝ univ f)
    {u v l r : ℝ} (hu : HasDerivAt f l u) (hv : HasDerivAt f r v) (hl : l < 0) (hr : 0 < r) :
    Tendsto f (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · refine tendsto_atTop_mono (support_line hf hu) ?_
    exact tendsto_atTop_add_const_left _ _ ((tendsto_const_mul_atTop_of_neg hl).mpr
      (tendsto_atBot_add_const_right _ _ tendsto_id))
  · refine tendsto_atTop_mono (support_line hf hv) ?_
    exact tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hr
      (tendsto_atTop_add_const_right _ _ tendsto_id))

/-- A lower tangent and an attainable upper comparison with the same
first variation identify the derivative of an infimum. -/
theorem deriv_sandwich {g : ℝ → ℝ} (hd : HasDerivAt g a x)
    (hl : ∀ y, f x + a * (y-x) ≤ f y)
    (hu : ∀ y, f y - f x ≤ g y - g x) : HasDerivAt f a x := by
  rw [hasDerivAt_iff_isLittleO] at hd ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hd
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards with y
  simp only [smul_eq_mul, Real.norm_eq_abs, one_mul]
  exact abs_le.mpr ⟨by linarith [abs_nonneg (g y - g x - (y-x)*a), hl y],
    by linarith [le_abs_self (g y - g x - (y-x)*a), hu y]⟩

end ConvexSlopes

end OWMR.Retail
