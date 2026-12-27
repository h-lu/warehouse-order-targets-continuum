module

public import Solution.DiscountFacts

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β m : ℝ} {V : R.State L → ℝ} {μ : Measure (R.Pair L)}

theorem fst_reduced (hu : R.Invariant μ) : ∀ᵐ s ∂μ.fst, R.Reduced s :=
  (ae_map_iff measurable_fst.aemeasurable (R.closed_reduced L).measurableSet).mpr
    (hu.2.1.mono fun _ h => h.1)

theorem fst_integrable (hu : R.FiniteLaw μ) : Integrable (fun s => ‖s‖) μ.fst :=
  (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mpr
    (hu.2.mono' (by fun_prop) (Eventually.of_forall fun x => by
      simpa only [Function.comp_apply,norm_norm] using norm_fst_le x))

theorem law_integrable (hh : h ∈ R.rates) (hu : R.FiniteLaw μ) :
    Integrable (fun q => R.cost h q.1 q.2) μ := by
  have := hu.1.1
  refine ((integrable_const (R.refCost h)).add (hu.2.const_mul (R.slope h))).mono'
    (R.cont_cost h).aestronglyMeasurable (hu.1.2.1.mono fun q hq => ?_)
  simp only [Real.norm_eq_abs,abs_of_nonneg (R.cost_nonneg hh hq.2.1.1),Pi.add_apply]
  exact (R.cost_state_bound hh hq.1 hq.2).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (norm_fst_le q) (R.slope_nonneg hh)) _)

theorem law_real (hh : h ∈ R.rates) (hu : R.FiniteLaw μ) :
    R.lawCost h μ = ENNReal.ofReal (∫ q, R.cost h q.1 q.2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (R.law_integrable hh hu)
    (hu.1.2.1.mono fun _ hq => R.cost_nonneg hh hq.2.1.1)).symm

theorem law_toReal (hh : h ∈ R.rates) (hu : R.FiniteLaw μ) :
    (R.lawCost h μ).toReal = ∫ q, R.cost h q.1 q.2 ∂μ := by
  rw [R.law_real hh hu,ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (hu.1.2.1.mono fun _ hq => R.cost_nonneg hh hq.2.1.1))]

theorem law_finite (hh : h ∈ R.rates) (hu : R.FiniteLaw μ) : R.lawCost h μ < ⊤ := by
  rw [R.law_real hh hu]
  exact ENNReal.ofReal_lt_top

theorem law_discount (hh : h ∈ R.rates) (hu : R.FiniteLaw μ)
    (hβ : β ∈ Ico 0 1) (H : R.DiscountFacts h β m V) : Integrable V μ.fst := by
  have := hu.1.1
  have hm : AEStronglyMeasurable V μ.fst :=
    H.test.meas.aestronglyMeasurable.congr
      ((R.fst_reduced hu.1).mono fun _ hs => R.patch_eq _ hs)
  have hi : Integrable (fun s => R.linearBound h β ‖s‖) μ.fst :=
    (((integrable_const _).add ((R.fst_integrable hu).const_mul _)).add
      (integrable_const _)).div_const _
  refine hi.mono' hm ((R.fst_reduced hu.1).mono fun s hs => ?_)
  exact (abs_of_nonneg (H.nonneg hs)).le.trans (H.bound hh hβ hs le_rfl)

theorem invariant_integral (hu : R.Invariant μ) (hi : Integrable V μ.fst) :
    Integrable (fun q => ∫ D, V (R.nextState q.1 q.2 D) ∂R.day) μ ∧
    (∫ q, ∫ D, V (R.nextState q.1 q.2 D) ∂R.day ∂μ) = ∫ s, V s ∂μ.fst := by
  have := hu.1
  rw [← hu.2.2] at hi
  have hj := hi.comp_measurable R.cont_nextState.measurable
  refine ⟨hj.integral_prod_left,?_⟩
  rw [← hu.2.2,integral_map R.cont_nextState.measurable.aemeasurable hi.aestronglyMeasurable]
  exact (integral_prod _ hj).symm

end OWMR.Retail
