module

public import Solution.Shortfall

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem integral_le_constant_on {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) {a : ℝ} {s : Set X}
    (hs : MeasurableSet s) (hl : ∀ᵐ x ∂μ, f x ≤ a ∧ (x ∉ s → f x ≤ 0)) :
    (∫ x, f x ∂μ) ≤ a * μ.real s := by
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const a hs]
  refine integral_mono_ae hf ((integrable_const _).indicator hs) ?_
  filter_upwards [hl] with x hx
  by_cases h : x ∈ s
  · simpa only [indicator_of_mem h] using hx.1
  · rw [indicator_of_notMem h]
    exact hx.2 h

variable (R : Retail)

theorem range_pos : 0 < R.Hmin + R.Pmin := add_pos R.Hmin_pos R.Pmin_pos

theorem marginal_mem (u : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    deriv R.G u - deriv R.G (u-z) ∈ Icc 0 (R.Hmin + R.Pmin) := by
  refine ⟨sub_nonneg.mpr (R.deriv_G_mono (sub_le_self u hz)), ?_⟩
  linarith [(R.deriv_G_mem u).2, (R.deriv_G_mem (u-z)).1]

theorem B_loss (L : ℕ) {h : ℝ} (hh : h ∈ R.rates) :
    (∫ w, deriv R.G (R.U h) - deriv R.G (R.U h - R.Z L w) ∂R.words L) = h - R.B L h := by
  rw [integral_sub (integrable_const _) (R.integrable_B L h),
    R.deriv_G_U (R.price_of_rate hh)]
  simp [B]

theorem B_loss_mem (L : ℕ) {h : ℝ} (hh : h ∈ R.rates) :
    h - R.B L h ∈ Icc 0 ((R.Hmin + R.Pmin) * R.rare L R.d) := by
  rw [← R.B_loss L hh]
  refine ⟨integral_nonneg fun w => (R.marginal_mem _ (R.Z_nonneg L w)).1,
    integral_le_constant_on ((integrable_const _).sub (R.integrable_B L h))
      (R.measurable_rare L R.d) ?_⟩
  refine Eventually.of_forall fun w => ⟨(R.marginal_mem _ (R.Z_nonneg L w)).2, fun hw => ?_⟩
  simp only [Pi.sub_apply]
  rw [R.Z_eq, max_eq_right (sub_nonpos.mpr (le_of_not_ge hw)), sub_zero, sub_self]

theorem B_limit (h : ℝ) (hh : h ∈ R.rates) : Tendsto (fun L => R.B L h) atTop (𝓝 h) := by
  have ht := tendsto_const_nhds (x := h) |>.sub
    ((R.limit_rare R.d).const_mul (R.Hmin + R.Pmin))
  rw [mul_zero, sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun L => sub_le_comm.mp (R.B_loss_mem L hh).2)
    (fun L => sub_nonneg.mp (R.B_loss_mem L hh).1)

theorem threshold_bound {L : ℕ} (hL : 0 < L) :
    R.threshold L ≤ (R.Hmin + R.Pmin) * R.rare L R.d := by
  have h := R.cutoff hL
  exact le_trans (by linarith [h.2.2.1]) (R.B_loss_mem L h.1).2

theorem threshold_limit : Tendsto R.threshold atTop (𝓝 0) := by
  have ht := (R.limit_rare R.d).const_mul (R.Hmin + R.Pmin)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact (eventually_gt_atTop 0).mono fun _ h => (R.cutoff h).1.1.le
  · exact (eventually_gt_atTop 0).mono fun _ h => R.threshold_bound h

theorem loss_integral {L : ℕ} (hL : 0 < L) :
    (∫ w, R.marginalLoss L (R.Z L w) ∂R.words L) = R.threshold L - R.B L (R.threshold L) :=
  R.B_loss L (R.cutoff hL).1

theorem root_proof : R.rootGoal := by
  refine ⟨R.B_limit, R.threshold_limit, ?_⟩
  filter_upwards [eventually_gt_atTop 0, R.threshold_limit.eventually (gt_mem_nhds R.Hmin_pos)]
    with L hL h
  have hb := (R.cutoff hL).2.2.2 h
  exact ⟨h, hb, by rw [R.loss_integral hL, hb, sub_zero], R.threshold_bound hL⟩

theorem threshold_root_limit :
    Tendsto (fun L : ℕ => R.threshold L ^ ((L : ℝ)⁻¹)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact hb.trans_le (Real.rpow_nonneg (R.cutoff hL).1.1.le _)
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop 0).and
    (R.laplace_limit.eventually (gt_mem_nhds hb))).exists
  let C := (R.Hmin + R.Pmin) * Real.exp (t * R.d)
  have hp : 0 < C := mul_pos R.range_pos (Real.exp_pos _)
  have hl : Tendsto (fun L : ℕ => C ^ (L : ℝ)⁻¹ * R.laplace t) atTop (𝓝 (R.laplace t)) := by
    have he := ((Real.continuousAt_const_rpow (b := 0) hp.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const (R.laplace t)
    simpa using he
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds ht')] with L hL h
  have hu := (R.threshold_bound hL).trans
    (mul_le_mul_of_nonneg_left (R.rare_le L R.d ht) R.range_pos.le)
  rw [← mul_assoc] at hu
  have h0 := (R.laplace_mem ht).1.le
  refine lt_of_le_of_lt (Real.rpow_le_rpow (R.cutoff hL).1.1.le hu
    (inv_nonneg.mpr (Nat.cast_nonneg L))) ?_
  rw [Real.mul_rpow hp.le (pow_nonneg h0 L), ← Real.rpow_natCast_mul h0,
    mul_inv_cancel₀ (by exact_mod_cast hL.ne'), Real.rpow_one]
  exact h

theorem rare_bound_proof : R.rareBoundGoal :=
  ⟨fun _ ht => ⟨R.laplace_mem ht, fun L => R.rare_le L R.d ht⟩, R.laplace_limit,
    R.threshold_root_limit⟩

end OWMR.Retail
