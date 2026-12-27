module

public import Obligations.Analysis
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-! Finite boxes, support under a continuous observation, and atomless sums.
We use genuine absence of atoms on ℝ, including for the image measure. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OWMR.Retail


theorem nullSingleton_of_noAtoms {μ : Measure ℝ} (h : NoAtoms μ) :
    NullSingletonClass μ :=
  ⟨fun _ => nonpos_iff_eq_zero.mp (not_lt.mp (fun hp =>
    h.not_isAtom _ (Measure.isAtom_singleton_iff.mpr hp)))⟩

theorem ae_avoid {μ : Measure ℝ} [NullSingletonClass μ] (x : ℝ) :
    ∀ᵐ y ∂μ, y ≠ x := measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)

/-- On the line a positive atom would have two disjoint positive open cuts
unless the restriction has singleton support. -/
theorem noAtoms_of_nullSingleton (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    NoAtoms μ := by
  constructor
  intro s ha
  have hn : μ.restrict s ≠ 0 := by
    intro h
    have h' := congrArg (fun m : Measure ℝ => m univ) h
    exact ha.pos.ne' (by simpa using h')
  obtain ⟨x, hx⟩ := Measure.nonempty_support hn
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ (μ.restrict s).support, y ≠ x := by
    by_contra! he
    have hzero : (μ.restrict s) univ = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [Measure.support_mem_ae (μ := μ.restrict s), ae_avoid (μ := μ.restrict s) x]
        with y hys hyx using (hyx (he y hys)).elim
    exact ha.pos.ne' (by simpa using hzero)
  obtain ⟨u, v, hu, hv, xu, yv, hd⟩ := t2_separation hne.symm
  have hp := (Measure.mem_support_iff_forall x).mp hx _ (hu.mem_nhds xu)
  have hq := (Measure.mem_support_iff_forall y).mp hy _ (hv.mem_nhds yv)
  rw [Measure.restrict_apply hu.measurableSet] at hp
  rw [Measure.restrict_apply hv.measurableSet] at hq
  have he := (ha.measure_eq_zero_or_eq inter_subset_right).resolve_left hp.ne'
  have hf := (ha.measure_eq_zero_or_eq inter_subset_right).resolve_left hq.ne'
  have hboth := measure_union (μ := μ) (s₁ := u ∩ s) (s₂ := v ∩ s) (hd.mono inter_subset_left inter_subset_left)
    (hv.measurableSet.inter ha.measurableSet)
  have hl := measure_mono (μ := μ) (union_subset (inter_subset_right (s := u) (t := s))
    (inter_subset_right (s := v) (t := s)))
  rw [hboth, he, hf] at hl
  exact absurd hl (not_le_of_gt (ENNReal.lt_add_right (measure_ne_top μ s) ha.pos.ne'))

theorem support_pi {ι X : Type} [Fintype ι] [MetricSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).support = {x | ∀ i, x i ∈ (μ i).support} := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed
    · rw [ofPred_forall]
      exact isClosed_iInter fun i =>
        Measure.isClosed_support.preimage (continuous_apply i)
    · exact ae_all_iff.mpr fun i =>
        Measure.tendsto_eval_ae_ae (μ := μ) (i := i) Measure.support_mem_ae
  · intro x hx
    apply (Measure.mem_support_iff_forall x).mpr
    intro U hU
    obtain ⟨r, hr, hUr⟩ := Metric.mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hUr)
    rw [Measure.pi_ball μ x hr]
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      ((Measure.mem_support_iff_forall _).mp (hx i) _ (Metric.ball_mem_nhds _ hr)).ne'

theorem support_image_mem {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {f : X → Y} (hf : Continuous f) (hm : Measurable f)
    {x : X} (hx : x ∈ μ.support) : f x ∈ (μ.map f).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨V, hV, ho, hxV⟩ := mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hV)
  rw [Measure.map_apply hm ho.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp hx _ (hf.continuousAt (ho.mem_nhds hxV))

theorem support_increasing {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [PartialOrder X]
    {μ : Measure X} {a b : X} {f : X → ℝ} (hμ : μ.support = Icc a b)
    (hab : a ≤ b) (hc : IsPreconnected (Icc a b)) (hf : Continuous f) (hm : Monotone f) :
    (μ.map f).support = Icc (f a) (f b) := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    apply (mem_ae_map_iff hf.measurable.aemeasurable measurableSet_Icc).mpr
    have he : ∀ᵐ x ∂μ, x ∈ Icc a b := hμ ▸ Measure.support_mem_ae (μ := μ)
    exact he.mono fun _ hx => ⟨hm hx.1, hm hx.2⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hc.intermediate_value (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      hf.continuousOn hy
    exact support_image_mem hf hf.measurable (hμ.symm ▸ hx)

/-- Disintegrate at the first date. Only the first summand must have diffuse law. -/
theorem sum_null {n : ℕ} {X : Type} [MeasurableSpace X]
    (μ : Fin (n+1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin (n+1) → X → ℝ) (hm : ∀ i, Measurable (f i))
    (hd : ∀ y, μ 0 {x | f 0 x = y} = 0) (y : ℝ) :
    Measure.pi μ {x | ∑ i, f i (x i) = y} = 0 := by
  have hp := (measurePreserving_piFinSuccAbove μ 0).symm
  have hs : MeasurableSet {x : Fin (n+1) → X | ∑ i, f i (x i) = y} :=
    measurableSet_eq_fun (Finset.measurable_fun_sum _ fun i _ =>
      (hm i).comp (measurable_pi_apply i)) measurable_const
  rw [← hp.measure_preimage hs.nullMeasurableSet,
    Measure.prod_apply_symm (hp.measurable hs)]
  rw [← lintegral_zero (μ := Measure.pi (fun j : Fin n => μ (Fin.succ j)))]
  apply lintegral_congr_ae
  filter_upwards with v
  refine measure_mono_null ?_ (hd (y - ∑ i : Fin n, f i.succ (v i)))
  intro x hx
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.sum_univ_succ, Fin.insertNth_zero, eq_sub_iff_add_eq] using hx

end OWMR.Retail
