module

public import Solution.Inverse

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem U_threshold_limit : Tendsto (fun L => R.U (R.threshold L)) atTop (𝓝 (R.U 0)) :=
  (R.cont_U.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr R.Pmin_pos) R.Hmin_pos)).tendsto.comp
    R.threshold_limit

theorem small_loss {f : Fin R.n → ℝ → ℝ} (hf : R.LocalY f) (ε : ℝ) (he : 0 < ε) :
    ∃ δ ∈ Ioo 0 R.d, ∀ᶠ L in atTop, ∀ z ∈ Ioc 0 δ,
      |R.marginalLoss L z / z - R.kappa f| ≤ ε := by
  have h := (R.slope_G hf).local_deriv
  have hc := h.self_of_nhds.1.tendsto
  rw [(R.deriv_G_at_U_zero hf).deriv] at hc
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
    (h.and (hc.eventually (Metric.ball_mem_nhds _ he)))
  refine ⟨min (r/2) (R.d/2), ⟨lt_min (half_pos hr) (half_pos R.d_pos),
    min_lt_of_right_lt (half_lt_self R.d_pos)⟩, ?_⟩
  filter_upwards [R.U_threshold_limit.eventually (Metric.ball_mem_nhds _ (half_pos hr))]
    with L hL
  let u := R.U (R.threshold L)
  change dist u (R.U 0) < r/2 at hL
  rw [Real.dist_eq, abs_lt] at hL
  intro z hz
  have hz' := hz.2.trans (min_le_left _ _)
  have ht {x : ℝ} (hx : x ∈ Ioo (u-z) u) : dist x (R.U 0) < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hL.1,hL.2,hx.1,hx.2]
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (deriv R.G) (deriv (deriv R.G))
    (sub_lt_self u hz.1) R.cont_deriv_G.continuousOn
    (fun x hx => (hb (ht hx)).1.2.hasDerivAt)
  rw [sub_sub_cancel] at hx'
  change |(deriv R.G u - deriv R.G (u-z))/z - R.kappa f| ≤ ε
  rw [← hx', ← Real.dist_eq]
  exact le_of_lt (hb (ht hx)).2

theorem inverse_density_proof : R.inverseDensityGoal := by
  intro f hf
  refine ⟨R.kappa_pos hf, fun i => (R.slope_u hf i).self.1, ?_, R.deriv_G_at_U_zero hf,
    R.cont_diff_G_local hf, R.small_loss hf⟩
  rw [kappa, inv_inv]
  exact (R.slope_U hf).self.1

end OWMR.Retail
