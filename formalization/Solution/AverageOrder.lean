module

public import Solution.Component

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


variable (R : Retail) {L : ℕ+} {μ : Measure (R.Pair L)}

theorem total_mean_pos : 0 < ∫ D, ∑ i, D i ∂R.day := by
  have hi : Integrable (fun D => ∑ i, D i) R.day := R.day_integrable (by fun_prop)
  have he := strict_integral (integrable_const (0:ℝ)) hi
    (R.total_positive_ae.mono fun _ hx => hx.le)
    (show 0 < R.day univ by simp) (R.total_positive_ae.mono fun _ hx _ => hx)
  simpa using he

theorem flow_balance (hu : R.FiniteLaw μ) : Integrable R.quantity μ ∧
    (∫ x, R.quantity x ∂μ) = ∫ D, ∑ i, D i ∂R.day := by
  have := hu.1.1
  have hi : Integrable R.back μ.fst := (R.fst_integrable hu).mono'
    R.cont_back.aestronglyMeasurable (Eventually.of_forall fun s =>
      (R.back_norm s).trans (norm_snd_le _))
  have hf : Integrable (fun x => R.back x.1) μ := hi.comp_measurable measurable_fst
  obtain ⟨hj,he⟩ := R.invariant_integral hu.1 hi
  let a := ∫ D, ∑ i, D i ∂R.day
  have hd : Integrable (fun D => ∑ i, D i) R.day := R.day_integrable (by fun_prop)
  have hq (x : R.Pair L) : (∫ D, R.back (R.nextState x.1 x.2 D) ∂R.day) = x.2.2 + a := by
    simp only [R.next_back]
    rw [integral_add (integrable_const _) hd,integral_const]
    simp [a]
  simp_rw [hq] at hj he
  have hp : Integrable (fun x => x.2.2) μ :=
    (hj.sub (integrable_const a)).congr (Eventually.of_forall fun _ => add_sub_cancel_right _ _)
  rw [integral_add hp (integrable_const _),Measure.fst,
    integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable] at he
  simp only [integral_const,probReal_univ,one_smul] at he
  refine ⟨hf.sub hp,?_⟩
  unfold quantity order
  rw [integral_sub hf hp,← he,add_sub_cancel_left]

theorem averageOrder_proof : R.averageOrderGoal := by
  intro L μ hu
  obtain ⟨hi,he⟩ := R.flow_balance hu
  have hp := he.symm ▸ R.total_mean_pos
  refine ⟨hi,he,hp,fun P hP => ?_⟩
  by_contra hn
  have hl : ∀ᵐ x ∂μ, R.quantity x ≤ 0 :=
    (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono fun x hx =>
      le_of_not_gt fun h => hn ⟨_,hP x hx h⟩
  exact hp.not_ge (integral_nonpos_of_ae hl)

end OWMR.Retail
