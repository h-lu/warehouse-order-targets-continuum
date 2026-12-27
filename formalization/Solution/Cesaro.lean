module

public import Solution.Accounting
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem constant_total (c : ℝ≥0∞) :
    Tendsto (fun t : ℕ => t * c / (t:ℝ≥0∞)) atTop (𝓝 c) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [mul_comm,div_eq_mul_inv,mul_assoc,← div_eq_mul_inv,
    ENNReal.div_self (by exact_mod_cast ht.ne') (ENNReal.natCast_ne_top _),mul_one]

theorem lower_by_shift {c : ℝ≥0∞} {N : ℕ → ℝ≥0∞} {k : ℕ}
    (hN : ∀ᶠ t in atTop, t * c ≤ N (t+k)) : c ≤ lowerAverage N := by
  rw [← (constant_total c).liminf_eq]
  exact (shift_averages (M := fun t => t * c) (k := k) (N := N) ENNReal.zero_ne_top
    (by simpa using hN)).2

theorem lower_by_sums {c : ℝ≥0∞} {N f : ℕ → ℝ≥0∞} {k : ℕ}
    (he : ∀ t, N t = ∑ i ∈ Finset.range t, f i) (h : ∀ t, c ≤ f (t+k)) :
    c ≤ lowerAverage N := by
  refine lower_by_shift (k := k) (Eventually.of_forall fun t => ?_)
  rw [he,add_comm t k,Finset.sum_range_add]
  refine le_add_left ?_
  simpa using Finset.sum_le_sum (s := Finset.range t) (fun i _ =>
    show c ≤ f (k+i) by rw [add_comm]; exact h i)

theorem average_by_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ} {f : ℕ → X → ℝ}
    (hf : ∀ t, Integrable (f t) μ) (hp : ∀ t, ∀ᵐ x ∂μ, 0 ≤ f t x)
    (hm : ∀ t, Measurable (f t))
    (ht : Tendsto (fun t => ∫ x, f t x ∂μ) atTop (𝓝 c)) :
    upperAverage (fun t => ∫⁻ x, ∑ j ∈ Finset.range t, ENNReal.ofReal (f j x) ∂μ) =
      ENNReal.ofReal c := by
  apply Tendsto.limsup_eq
  refine (ENNReal.tendsto_ofReal ht.cesaro).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht'
  rw [lintegral_finsetSum _ (fun j _ => (hm j).ennreal_ofReal),inv_mul_eq_div,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast ht'), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg_of_ae (hp i))]
  exact congrArg (· / (t:ℝ≥0∞)) (Finset.sum_congr rfl fun i _ =>
    ofReal_integral_eq_lintegral_ofReal (hf i) (hp i))

theorem tendsto_by_agreement {X : Type} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ} {f g : ℕ → X → ℝ} {F G : X → ℝ}
    (hf : ∀ t, Measurable (f t)) (hg : ∀ t, Measurable (g t))
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hfb : ∀ t, ∀ᵐ x ∂μ, ‖f t x‖ ≤ F x) (hgb : ∀ t, ∀ᵐ x ∂μ, ‖g t x‖ ≤ G x)
    (he : ∀ᵐ x ∂μ, ∀ᶠ t in atTop, f t x = g t x)
    (hc : ∀ t, (∫ x, g t x ∂μ) = c) : Tendsto (fun t => ∫ x, f t x ∂μ) atTop (𝓝 c) := by
  have h := tendsto_integral_of_dominated_convergence (F := fun t x => f t x - g t x)
    (f := fun _ => (0:ℝ)) (F + G)
    (fun t => ((hf t).sub (hg t)).aestronglyMeasurable) (hF.add hG)
    (fun t => ((hfb t).and (hgb t)).mono fun _ h =>
      (norm_sub_le _ _).trans (add_le_add h.1 h.2)) (he.mono fun _ h =>
        tendsto_const_nhds.congr' (h.mono fun _ h' => (sub_eq_zero.mpr h').symm))
  simp only [integral_zero] at h
  have hh := h.add_const c
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun t => by
    rw [integral_sub (hF.mono' (hf t).aestronglyMeasurable (hfb t))
      (hG.mono' (hg t).aestronglyMeasurable (hgb t)),hc,sub_add_cancel])

end OWMR.Retail
