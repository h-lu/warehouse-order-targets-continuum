module

public import Solution.Pooling

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem integral_strict_event {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g)
    {s : Set X} (hs : 0 < μ s) (hlt : ∀ x ∈ s, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf]
  apply (integral_pos_iff_support_of_nonneg_ae
    (hle.mono fun _ h => sub_nonneg.mpr h) (hg.sub hf)).mpr
  exact hs.trans_le (measure_mono fun x hx => (sub_pos.mpr (hlt x hx)).ne')

theorem integral_strict_support {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g)
    (hfc : Continuous f) (hgc : Continuous g)
    {x : X} (hx : x ∈ μ.support) (hlt : f x < g x) :
    (∫ y, f y ∂μ) < ∫ y, g y ∂μ :=
  integral_strict_event hf hg hle
    ((Measure.mem_support_iff_forall _).mp hx _ ((isOpen_lt hfc hgc).mem_nhds hlt))
    (fun _ hy => hy)

variable (R : Retail)

theorem words_integrable {j : ℕ} {f : (Fin j → R.Vec) → ℝ} (hf : Continuous f) :
    Integrable f (R.words j) :=
  integrable_compact_ae (R.wordBox_compact _) (R.words_ae _) hf.continuousOn

theorem day_integrable {f : R.Vec → ℝ} (hf : Continuous f) : Integrable f R.day :=
  integrable_compact_ae isCompact_Icc R.day_ae hf.continuousOn

@[fun_prop] theorem cont_Z (L : ℕ) : Continuous (R.Z L) := by unfold Z; fun_prop

theorem X_mem (L : ℕ) {w : Fin L → R.Vec} (hw : w ∈ R.wordBox L) :
    R.X L w ∈ Icc 0 ((L : ℝ) * R.total) := by
  rw [← R.X_support]
  exact support_image_mem (R.cont_X _) (R.cont_X _).measurable
    (by rwa [R.words_support])

theorem X_surj {L : ℕ} {x : ℝ} (hx : x ∈ Icc 0 ((L : ℝ) * R.total)) :
    ∃ w ∈ (R.words L).support, R.X L w = x := by
  have h := R.wordBox_connected L
  have h0 : (0 : Fin L → R.Vec) ∈ R.wordBox L := fun _ => ⟨le_rfl,R.A_nonneg⟩
  have hA : (fun _ => R.A) ∈ R.wordBox L := fun _ => ⟨R.A_nonneg,le_rfl⟩
  rw [R.words_support]
  apply h.intermediate_value h0 hA (R.cont_X _).continuousOn
  simpa [X, total] using hx

theorem edge_neg {L : ℕ} (hL : 0 < L) : R.edge L < 0 := by
  have h : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  exact sub_neg.mpr (R.d_lt_total.trans_le (le_mul_of_one_le_left R.total_pos.le h))

theorem mass_Z_zero {L : ℕ} (hL : 0 < L) : 0 < R.words L {w | R.Z L w = 0} := by
  have h0 : (0 : Fin L → R.Vec) ∈ (R.words L).support := by
    rw [R.words_support]
    exact fun _ => ⟨le_rfl, R.A_nonneg⟩
  apply (Measure.mem_support_iff_forall _).mp h0
  have he : R.edge L + R.X L 0 < 0 := by simpa [X] using R.edge_neg hL
  filter_upwards [((continuous_const.add (R.cont_X L)).continuousAt.eventually
    (gt_mem_nhds he))] with w hw
  exact max_eq_right (le_of_lt hw)

theorem mass_Z_pos (L : ℕ) : 0 < R.words L {w | 0 < R.Z L w} := by
  have hA : (fun _ => R.A) ∈ (R.words L).support := by
    rw [R.words_support]
    exact fun _ => ⟨R.A_nonneg,le_rfl⟩
  apply (Measure.mem_support_iff_forall _).mp hA
  have he : 0 < R.Z L (fun _ => R.A) := by simpa [Z, edge, X, total] using R.d_pos
  exact (R.cont_Z L).continuousAt (lt_mem_nhds he)

theorem deriv_G_bound (x : ℝ) : ‖deriv R.G x‖ ≤ R.Hmin + R.Pmin := by
  have h := R.deriv_G_mem x
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [h.1,R.Hmin_pos], by linarith [h.2,R.Pmin_pos]⟩

theorem price_of_nonneg {h : ℝ} (hh : h ∈ Icc 0 R.Hmin) : h ∈ R.prices :=
  ⟨R.zero_price.1.trans hh.1, hh.2⟩

theorem integrable_B (L : ℕ) (h : ℝ) :
    Integrable (fun w => deriv R.G (R.U h - R.Z L w)) (R.words L) :=
  R.words_integrable (by fun_prop)

theorem cont_B (L : ℕ) : ContinuousOn (R.B L) (Icc 0 R.Hmin) := by
  refine continuousOn_of_dominated (F := fun h w => deriv R.G (R.U h - R.Z L w))
    (fun h _ => (R.integrable_B L h).aestronglyMeasurable)
    (fun h _ => Eventually.of_forall fun w => R.deriv_G_bound _)
    (integrable_const _) (Eventually.of_forall fun w => ?_)
  exact R.cont_deriv_G.comp_continuousOn
    ((R.cont_U.mono (fun _ => R.price_of_nonneg)).sub continuousOn_const)

theorem B_strict {L : ℕ} (hL : 0 < L) : StrictMonoOn (R.B L) (Icc 0 R.Hmin) := by
  intro x hx y hy h
  have hpx := R.price_of_nonneg hx
  have hpy := R.price_of_nonneg hy
  refine integral_strict_event (R.integrable_B L x) (R.integrable_B L y)
    (Eventually.of_forall fun w =>
      R.deriv_G_mono (sub_le_sub_right (R.U_strict hpx hpy h).le _)) (R.mass_Z_zero hL) ?_
  intro w hw
  change R.Z L w = 0 at hw
  rwa [hw, sub_zero, sub_zero, R.deriv_G_U hpx, R.deriv_G_U hpy]

theorem B_zero (L : ℕ) : R.B L 0 < 0 := by
  have h := R.deriv_G_U R.zero_price
  have hl : (fun w => deriv R.G (R.U 0 - R.Z L w)) ≤ᵐ[R.words L] fun _ => (0 : ℝ) :=
    Eventually.of_forall fun w =>
      (R.deriv_G_mono (sub_le_self _ (show 0 ≤ R.Z L w from le_max_right _ _))).trans h.le
  have he := integral_strict_event (R.integrable_B L 0) (integrable_const _) hl
    (R.mass_Z_pos L) (fun w hw => R.deriv_G_lt R.zero_price
      (neg_lt_zero.mpr R.Pmin_pos) (sub_lt_self _ hw))
  simpa [B] using he

/-- If the top rate already satisfies the sign test, no zero at the top
is required. Otherwise the intermediate value is the right endpoint. -/
theorem cutoff {L : ℕ} (hL : 0 < L) :
    R.threshold L ∈ R.rates ∧ R.cutoffSet L = Ioc 0 (R.threshold L) ∧
    R.B L (R.threshold L) ≤ 0 ∧ (R.threshold L < R.Hmin → R.B L (R.threshold L) = 0) := by
  have hs := R.B_strict hL
  have ht : R.Hmin ∈ Icc 0 R.Hmin := ⟨R.Hmin_pos.le, le_rfl⟩
  by_cases h : R.B L R.Hmin ≤ 0
  · have he : R.cutoffSet L = Ioc 0 R.Hmin := by
      ext x
      exact ⟨fun hx => hx.1, fun hx =>
        ⟨hx, (hs.monotoneOn ⟨hx.1.le,hx.2⟩ ht hx.2).trans h⟩⟩
    have e : R.threshold L = R.Hmin := by rw [threshold, he, csSup_Ioc R.Hmin_pos]
    rw [e]
    exact ⟨⟨R.Hmin_pos,le_rfl⟩, he, h, fun hh => (lt_irrefl _ hh).elim⟩
  obtain ⟨t, ht', he⟩ := intermediate_value_Icc R.Hmin_pos.le (R.cont_B L)
    (show (0 : ℝ) ∈ Icc (R.B L 0) (R.B L R.Hmin) from ⟨(R.B_zero L).le, le_of_not_ge h⟩)
  have hp : 0 < t := ht'.1.lt_of_ne fun e => (R.B_zero L).ne (e.symm ▸ he)
  have hc : R.cutoffSet L = Ioc 0 t := by
    ext x
    refine ⟨fun hx => ⟨hx.1.1,(hs.le_iff_le ⟨hx.1.1.le,hx.1.2⟩ ht').mp
      (hx.2.trans he.ge)⟩, fun hx => ?_⟩
    have hu := hx.2.trans ht'.2
    exact ⟨⟨hx.1,hu⟩,(hs.monotoneOn ⟨hx.1.le,hu⟩ ht' hx.2).trans he.le⟩
  have e : R.threshold L = t := by rw [threshold, hc, csSup_Ioc hp]
  rw [e]
  exact ⟨⟨hp,ht'.2⟩,hc,he.le,fun _ => he⟩

theorem threshold_proof : R.thresholdGoal :=
  fun L hL => ⟨R.mass_Z_zero hL, R.mass_Z_pos L, fun h _ => R.integrable_B L h,
    R.cont_B L, R.B_strict hL, R.B_zero L, R.cutoff hL⟩

end OWMR.Retail
