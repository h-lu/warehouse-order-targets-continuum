module

public import Solution.LocalDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem PositiveSlope.self {g v : ℝ → ℝ} {x : ℝ} (h : PositiveSlope g v x) :
    HasDerivAt g (v x) x ∧ 0 < v x ∧ ContinuousAt v x := h.self_of_nhds

theorem PositiveSlope.sum {I : Type} [Fintype I] [Nonempty I] {g v : I → ℝ → ℝ} {x : ℝ}
    (h : ∀ i, PositiveSlope (g i) (v i) x) :
    PositiveSlope (fun y => ∑ i, g i y) (fun y => ∑ i, v i y) x := by
  filter_upwards [eventually_all.mpr h] with y hy
  exact ⟨HasDerivAt.fun_sum (fun i _ => (hy i).1),
    Finset.sum_pos (fun i _ => (hy i).2.1) Finset.univ_nonempty,
    tendsto_finsetSum _ fun i _ => (hy i).2.2⟩

theorem PositiveSlope.local_deriv {g v : ℝ → ℝ} {x : ℝ} (h : PositiveSlope g v x) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (deriv g) y ∧ DifferentiableAt ℝ g y := by
  have he : v =ᶠ[𝓝 x] deriv g := h.mono fun _ hy => hy.1.deriv.symm
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy hey
  exact ⟨hy.2.2.congr hey, hy.1.differentiableAt⟩

variable (R : Retail) {f : Fin R.n → ℝ → ℝ}

theorem slope_u (hf : R.LocalY f) (i : Fin R.n) :
    PositiveSlope (R.u i) (fun l => ((R.H i + R.P i) * f i (R.u i l))⁻¹) 0 := by
  obtain ⟨δ,hδ,hd,hc,hp⟩ := hf i
  have h : PositiveSlope (deriv (R.Gi i)) (fun x => (R.H i + R.P i) * f i x) (R.u i 0) := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self (R.u i 0) hδ) (lt_add_of_pos_right _ hδ)]
      with x hx
    have ha := ((cdf_deriv hd hc hx).const_mul (R.H i + R.P i)).sub_const (R.P i)
    refine ⟨ha.congr_of_eventuallyEq (Eventually.of_forall (R.deriv_Gi i)),
      mul_pos (add_pos (R.positive i).2.1 (R.positive i).2.2) (hp x hx),
      continuousAt_const.mul (hc.continuousAt (isOpen_Ioo.mem_nhds hx))⟩
  have hi := Ioo_mem_nhds (neg_lt_zero.mpr (R.positive i).2.2) (R.positive i).2.1
  refine h.inverse (u := R.u i) ?_ ?_
  · filter_upwards [hi] with l hl
    exact (R.cont_u i).continuousAt (Icc_mem_nhds hl.1 hl.2)
  · filter_upwards [hi] with l hl
    exact (R.u_inverse i (Ioo_subset_Icc_self hl)).2.2

def localSum (f : Fin R.n → ℝ → ℝ) (l : ℝ) : ℝ :=
  ∑ i, ((R.H i + R.P i) * f i (R.u i l))⁻¹

theorem slope_U (hf : R.LocalY f) : PositiveSlope R.U (R.localSum f) 0 := by
  let _ := R.index_exists
  exact PositiveSlope.sum (R.slope_u hf)

theorem kappa_pos (hf : R.LocalY f) : 0 < R.kappa f :=
  inv_pos.mpr (R.slope_U hf).self.2.1

theorem slope_G (hf : R.LocalY f) :
    PositiveSlope (deriv R.G) (fun x => (R.localSum f (deriv R.G x))⁻¹) (R.U 0) := by
  have h : PositiveSlope R.U (R.localSum f) (deriv R.G (R.U 0)) := by
    rw [R.deriv_G_U R.zero_price]
    exact R.slope_U hf
  apply h.inverse (Eventually.of_forall fun _ => R.cont_deriv_G.continuousAt)
  have hl := R.U_strict R.price_low R.zero_price (neg_lt_zero.mpr R.Pmin_pos)
  have hr := R.U_strict R.zero_price R.price_high R.Hmin_pos
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  exact R.U_deriv_G_middle (Ioo_subset_Icc_self hy)

theorem deriv_G_at_U_zero (hf : R.LocalY f) :
    HasDerivAt (deriv R.G) (R.kappa f) (R.U 0) := by
  have h := (R.slope_G hf).self.1
  rwa [R.deriv_G_U R.zero_price] at h

theorem cont_diff_G_local (hf : R.LocalY f) :
    ∃ δ : ℝ, 0 < δ ∧
      let I := Ioo (R.U 0 - δ) (R.U 0 + δ)
      ContinuousOn (deriv (deriv R.G)) I ∧ ∀ x ∈ I, DifferentiableAt ℝ (deriv R.G) x := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (R.slope_G hf).local_deriv
  have hb (x) (hx : x ∈ Ioo (R.U 0 - δ) (R.U 0 + δ)) : dist x (R.U 0) < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1,hx.2]
  exact ⟨δ,hδ, fun x hx => (h (hb x hx)).1.continuousWithinAt,
    fun x hx => (h (hb x hx)).2⟩

end OWMR.Retail
