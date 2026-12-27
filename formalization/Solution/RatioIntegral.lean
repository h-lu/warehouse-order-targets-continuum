module

public import Solution.ProductDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {c p β : R.Vec} {δ : ℝ} {q : Fin R.n → ℝ → ℝ}

theorem scale_weight (c p : R.Vec) (δ : ℝ) (q : Fin R.n → ℝ → ℝ) (L : ℕ)
    (x : Fin L → R.Vec) :
    R.slack L x * R.tablePDF c p δ q L x =
      (R.simplex L).indicator (fun y => R.weight c p L y * R.productRatio δ q L y) x := by
  by_cases hx : x ∈ R.smallBox L δ
  · have hp : R.tablePDF c p δ q L x =
        (∏ j, ∏ i, c i * x j i ^ (p i-1)) * ∏ j, ∏ i, q i (x j i) := by
      rw [tablePDF, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => indicator_of_mem (hx j i) _
    by_cases h : R.X L x ≤ R.d
    · have hs : x ∈ R.simplex L := ⟨fun j i => (hx j i).1.le,h⟩
      rw [indicator_of_mem hs,slack,max_eq_left (sub_nonneg.mpr h),hp,weight,
        productRatio,indicator_of_mem hx,mul_assoc]
    · have hs : x ∉ R.simplex L := fun hn => h hn.2
      rw [indicator_of_notMem hs,slack,max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_mul]
  · have hp : R.tablePDF c p δ q L x = 0 := by
      have hn : ¬∀ j i, x j i ∈ Ioc 0 δ := hx
      push Not at hn
      obtain ⟨j,i,hji⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem hji _))
    rw [hp,mul_zero]
    by_cases hs : x ∈ R.simplex L
    · rw [indicator_of_mem hs,productRatio,indicator_of_notMem hx,mul_zero]
    · rw [indicator_of_notMem hs]

theorem ratio_integrable (h : R.Ratios c p β δ q) (L : ℕ) :
    Integrable (R.productRatio δ q L) (R.normalized c p L) := by
  have hi := (R.integrable_slack L).integrableOn (s := R.smallBox L δ)
  rw [IntegrableOn, R.tablePDF_density h, integrable_withDensity_iff
    (R.tablePDF_measurable h L).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simp_rw [ENNReal.toReal_ofReal (R.tablePDF_nonneg h L _),
    R.scale_weight] at hi
  rw [integrable_indicator_iff (R.measurable_simplex L)] at hi
  rw [normalized, integrable_withDensity_iff (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hi.integrable.div_const (R.simplexScale c p L)).congr ?_
  filter_upwards [R.simplex_ae L] with x hx
  rw [ENNReal.toReal_ofReal (div_nonneg (R.weight_nonneg h.1 L hx.1) (R.scale_pos h.1 L).le)]
  ring

theorem ratio_integral (h : R.Ratios c p β δ q) (L : ℕ) :
    R.EZ L = R.outside δ L + R.simplexScale c p L *
      (∫ x, R.productRatio δ q L x ∂R.normalized c p L) := by
  rw [R.EZ_slack, ← integral_add_compl (R.measurable_smallBox L δ) (R.integrable_slack L),
    add_comm, outside, R.normalized_integral h.1, mul_div_cancel₀ _ (R.scale_pos h.1 L).ne']
  congr 1
  rw [R.tablePDF_density h, integral_withDensity_eq_integral_toReal_smul
    (R.tablePDF_measurable h L).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator (R.measurable_simplex L)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [ENNReal.toReal_ofReal (R.tablePDF_nonneg h L x),smul_eq_mul]
  rw [mul_comm]
  exact R.scale_weight _ _ _ _ _ _

theorem ratio_integral_proof : R.ratioIntegralGoal :=
  fun _ _ _ _ _ h L _ => ⟨R.ratio_integrable h L,R.ratio_integral h L⟩

end OWMR.Retail
