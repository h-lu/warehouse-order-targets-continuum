module

public import Solution.SlideRoom

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {h a c K ε : ℝ} {W : R.State L → ℝ}
  {t : ℕ} {v D : R.Vec}

/-- A normalized variation with the smallest possible test value on changes
that leave the domain. The lower comparison can then be iterated at every date. -/
def variation (a K : ℝ) (W : R.State L → ℝ) (t : ℕ) (ε : ℝ) (s : R.State L) : ℝ :=
  open Classical in
  if s ∈ R.fixedSet L a ∧ R.slide t ε s ∈ R.fixedSet L a then
    (W (R.slide t ε s) - W s) / |ε| else -K

theorem variation_meas (hc : ContinuousOn W (R.fixedSet L a)) (K : ℝ) (t : ℕ) (ε : ℝ) :
    Measurable (R.variation a K W t ε) := by
  classical
  let X := R.fixedSet L a ∩ (R.slide t ε ⁻¹' R.fixedSet L a)
  have hX : IsClosed X := (R.fixed_closed _ _).inter
    ((R.fixed_closed _ _).preimage (R.cont_slide t ε))
  have hf : ContinuousOn (fun x => (W (R.slide t ε x) - W x)/|ε|) X :=
    ((hc.comp' (R.cont_slide t ε).continuousOn (fun _ (hx : _ ∈ X) => hx.2)).sub
      (hc.mono inter_subset_left)).div_const _
  have hm := measurable_patch hX hf.lowerSemicontinuousOn
  have hm' : Measurable (fun x => if x ∈ X then X.indicator
      (fun x => (W (R.slide t ε x) - W x)/|ε|) x else -K) :=
    Measurable.ite hX.measurableSet hm measurable_const
  convert hm' using 1
  funext x
  symm
  unfold variation
  split
  next hx => rw [indicator_of_mem hx]; exact (ite_eq_left hx).symm
  next hx => exact (ite_eq_right hx).symm

theorem variation_bound (hK : 0 ≤ K) (hk : R.UniformBound a K W) (t : ℕ) (ε : ℝ)
    (s : R.State L) : |R.variation a K W t ε s| ≤ K := by
  unfold variation
  split
  next hs =>
    rcases eq_or_ne ε 0 with rfl|he
    · simpa using hK
    rw [abs_div,abs_abs,div_le_iff₀ (abs_pos.mpr he)]
    exact ((hk _ hs.2).2 _ hs.1).trans (mul_le_mul_of_nonneg_left (R.slide_norm s t ε) hK)
  next => rw [abs_neg,abs_of_nonneg hK]

theorem variation_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → R.State L} (hf : Measurable f) (hc : ContinuousOn W (R.fixedSet L a))
    (hK : 0 ≤ K) (hk : R.UniformBound a K W) (t : ℕ) (ε : ℝ) :
    Integrable (fun x => R.variation a K W t ε (f x)) μ :=
  Integrable.of_bound ((R.variation_meas hc K t ε).comp hf).aestronglyMeasurable K
    (Eventually.of_forall fun _ => R.variation_bound hK hk _ _ _)

theorem FixedValue.variation_le {R : Retail} {s : R.State L} {W : R.State L → ℝ} {v : R.Vec}
    (H : R.FixedValue h a c W) (ha : a ≤ 0) (hK : 0 ≤ K) (hk : R.UniformBound a K W)
    (ht : 0 < t) (hl : t < (L:ℕ)) (hs : s ∈ R.fixedSet L a)
    (hv : R.FixedMin h a c W s v) (ε : ℝ) :
    R.variation a K W t ε s ≤
      ∫ D, R.variation a K W (t+1) ε (R.nextState s (v,a) D) ∂R.day := by
  by_cases hy : R.slide t ε s ∈ R.fixedSet L a
  · have hu := R.slide_allowed hl hy hv.1
    have hh := H.le hy hu
    have hb := hv.2
    unfold objective cost at hh hb
    rw [R.slide_front hl] at hh
    have h₁ := R.fixed_integrable ha H.cont hy hu
    have h₂ := R.fixed_integrable ha H.cont hs hv.1
    rw [variation,ite_eq_left ⟨hs,hy⟩]
    refine le_trans (div_le_div_of_nonneg_right (show W (R.slide t ε s) - W s ≤
      (∫ D, W (R.nextState (R.slide t ε s) (v,a) D) ∂R.day) -
      (∫ D, W (R.nextState s (v,a) D) ∂R.day) by linarith) (abs_nonneg ε)) ?_
    rw [← integral_sub h₁ h₂,← integral_div]
    apply le_of_eq
    refine integral_congr_ae ?_
    filter_upwards [R.day_ae] with D hd
    rw [variation,ite_eq_left ⟨R.fixed_next ha hs hv.1 hd,R.slide_in ha ht hl hy hv.1 hd⟩,
      R.slide_next ht]
  · rw [variation,ite_eq_right (fun h => hy h.2)]
    exact le_mean (R.variation_int (R.cont_nextState.measurable.comp ((measurable_const (a := (s,v,a))).prodMk measurable_id)) H.cont hK hk _ _)
      (Eventually.of_forall fun D => (abs_le.mp (R.variation_bound hK hk _ _ _)).1)

end OWMR.Retail
