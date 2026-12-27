module

public import Solution.Reverse

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {B K : ℝ}
  {F G : ℝ → (ℕ → R.Vec) → ℝ} {f g : (ℕ → R.Vec) → ℝ}

/-- The finite-horizon bound is uniform over the demand streams. The one-sided
derivative is only required pointwise on their support. -/
theorem stream_limit (hm : ∀ l, Measurable (F l))
    (hb : ∀ D, R.InBox D → ∀ l ∈ Ioc (0 : ℝ) 1, |F l D| ≤ B*l)
    (ht : ∀ D, R.InBox D → Tendsto (fun l => F l D / l) (𝓝[>] 0) (𝓝 (f D))) :
    Integrable f R.stream ∧
    (∀ᶠ l in 𝓝[>] (0 : ℝ), Integrable (fun D => F l D / l) R.stream) ∧
    Tendsto (fun l => ∫ D, F l D / l ∂R.stream) (𝓝[>] 0) (𝓝 (∫ D, f D ∂R.stream)) := by
  have he (l : ℝ) (hl : l ∈ Ioc (0 : ℝ) 1) (D) (hd : R.InBox D) : ‖F l D / l‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hl.1]
    exact (div_le_iff₀ hl.1).mpr (hb D hd l hl)
  have ha (l : ℝ) : AEStronglyMeasurable (fun D => F l D/l) R.stream :=
    ((hm l).div_const _).aestronglyMeasurable
  have hv : ∀ᵐ D ∂R.stream, Tendsto (fun l => F l D / l) (𝓝[>] 0) (𝓝 (f D)) := R.stream_ae.mono ht
  have hw : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ᵐ D ∂R.stream, ‖F l D / l‖ ≤ B := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with l hl
    exact R.stream_ae.mono (he l hl)
  refine ⟨(integrable_const B).mono' (aestronglyMeasurable_of_tendsto_ae _ ha hv) ?_,
    hw.mono fun l hl => (integrable_const B).mono' (ha l) hl,
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall ha) hw (integrable_const B) hv⟩
  filter_upwards [R.stream_ae] with D hd
  exact le_of_tendsto (ht D hd).norm
    ((show ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioc (0 : ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).mono
      fun l hl => he l hl D hd)

theorem directional_limit (hm : ∀ l, Measurable (F l)) (hm' : ∀ l, Measurable (G l))
    (hb : ∀ D, R.InBox D → ∀ l ∈ Ioc (0 : ℝ) 1, |F l D| ≤ B*l ∧ |G l D| ≤ B*l)
    (ht : ∀ D, R.InBox D → Tendsto (fun l => F l D / l) (𝓝[>] 0) (𝓝 (-f D)))
    (ht' : ∀ D, R.InBox D → Tendsto (fun l => G l D / l) (𝓝[>] 0) (𝓝 (g D)))
    (hp : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∃ w, Integrable w R.stream ∧ 0 ≤ (∫ D, w D ∂R.stream) ∧
      ∀ D, R.InBox D → w D ≤ F l D + K * G l D) :
    Integrable f R.stream ∧ Integrable g R.stream ∧
      (∫ D, f D ∂R.stream) ≤ K * (∫ D, g D ∂R.stream) := by
  obtain ⟨hf,hF,h₁⟩ := stream_limit (f := fun D => -f D) hm
    (fun D hd l hl => (hb D hd l hl).1) ht
  obtain ⟨hg,hG,h₂⟩ := stream_limit hm' (fun D hd l hl => (hb D hd l hl).2) ht'
  refine ⟨integrable_neg_iff.mp hf,hg,?_⟩
  rw [integral_neg] at h₁
  apply sub_nonneg.mp
  rw [sub_eq_neg_add]
  refine ge_of_tendsto (h₁.add (h₂.const_mul K)) ?_
  filter_upwards [hF,hG,hp,self_mem_nhdsWithin] with l h₃ h₄ h₅ hl
  obtain ⟨w,hi,hn,hw⟩ := h₅
  have hl' : 0 ≤ l := le_of_lt hl
  rw [← integral_const_mul,← integral_add h₃ (h₄.const_mul K)]
  have hw' : 0 ≤ ∫ D, w D / l ∂R.stream := by
    rw [integral_div]; exact div_nonneg hn hl'
  refine hw'.trans (integral_mono_ae (hi.div_const l) (h₃.add (h₄.const_mul K)) ?_)
  filter_upwards [R.stream_ae] with D hd
  exact (div_le_div_of_nonneg_right (hw D hd) hl').trans_eq
    (by simp only [add_div,mul_div_assoc])

end OWMR.Retail
