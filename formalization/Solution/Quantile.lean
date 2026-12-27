module

public import Solution.Loss

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) (i : Fin R.n)

theorem zero_price : 0 ∈ R.prices := ⟨neg_nonpos.mpr R.Pmin_pos.le, R.Hmin_pos.le⟩

theorem price_mem {l : ℝ} (hl : l ∈ R.prices) : l ∈ Icc (-R.P i) (R.H i) :=
  ⟨(neg_le_neg (R.Pmin_le i)).trans hl.1, hl.2.trans (R.Hmin_le i)⟩

theorem price_of_rate {h : ℝ} (hh : h ∈ R.rates) : h ∈ R.prices :=
  ⟨R.zero_price.1.trans hh.1.le, hh.2⟩

/-- The extremal prices are inverted on the closed demand interval.
Outside the interval the corresponding marginal can be constant. -/
theorem u_inverse {l : ℝ} (hl : l ∈ Icc (-R.P i) (R.H i)) :
    R.u i l ∈ Icc 0 (R.endpoint i) ∧
    R.F i (R.u i l) = (R.P i + l) / (R.P i + R.H i) ∧
    deriv (R.Gi i) (R.u i l) = l := by
  have hs := intermediate_value_Icc (R.endpoint_pos i).le (R.cont_deriv_Gi i).continuousOn
  rw [R.deriv_Gi_low i le_rfl, R.deriv_Gi_high i le_rfl] at hs
  obtain ⟨x, hx, he⟩ := hs hl
  have hp := add_pos (R.positive i).2.2 (R.positive i).2.1
  have hFx : R.F i x = (R.P i + l) / (R.P i + R.H i) := by
    rw [eq_div_iff hp.ne']
    rw [R.deriv_Gi] at he
    linarith
  have hx' : R.u i l = x := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hx, hFx.ge⟩, ?_⟩
    rintro y ⟨hy, hFy⟩
    exact (R.F_strict i).le_iff_le hx hy |>.mp (hFx.le.trans hFy)
  rw [hx']
  exact ⟨hx, hFx, he⟩

theorem u_mem {l : ℝ} (hl : l ∈ R.prices) : R.u i l ∈ Icc 0 (R.endpoint i) :=
  (R.u_inverse i (R.price_mem i hl)).1

theorem deriv_at_u {l : ℝ} (hl : l ∈ R.prices) : deriv (R.Gi i) (R.u i l) = l :=
  (R.u_inverse i (R.price_mem i hl)).2.2

theorem u_strict : StrictMonoOn (R.u i) (Icc (-R.P i) (R.H i)) := by
  intro a ha b hb h
  exact (R.deriv_Gi_mono i).reflect_lt
    (by rwa [(R.u_inverse i ha).2.2, (R.u_inverse i hb).2.2])

theorem cont_u : ContinuousOn (R.u i) (Icc (-R.P i) (R.H i)) := by
  refine continuous_via_inverse (R.cont_deriv_Gi i).continuousOn (R.deriv_Gi_strict i).injOn
    (fun _ hl => (R.u_inverse i hl).1) ?_
  exact continuousOn_id.congr fun _ hl => (R.u_inverse i hl).2.2

theorem u_left : R.u i (-R.P i) = 0 := by
  have h := R.u_inverse i (left_mem_Icc.mpr
    (neg_nonpos.mpr (R.positive i).2.2.le |>.trans (R.positive i).2.1.le))
  exact (R.deriv_Gi_strict i).injOn h.1 (left_mem_Icc.mpr (R.endpoint_pos i).le)
    (h.2.2.trans (R.deriv_Gi_low i le_rfl).symm)

theorem u_right : R.u i (R.H i) = R.endpoint i := by
  have h := R.u_inverse i (right_mem_Icc.mpr
    (neg_nonpos.mpr (R.positive i).2.2.le |>.trans (R.positive i).2.1.le))
  exact (R.deriv_Gi_strict i).injOn h.1 (right_mem_Icc.mpr (R.endpoint_pos i).le)
    (h.2.2.trans (R.deriv_Gi_high i le_rfl).symm)

theorem deriv_lt_price {l y : ℝ} (hl : l ∈ R.prices)
    (hp : -R.P i < l) (hy : y < R.u i l) : deriv (R.Gi i) y < l := by
  rcases le_total y 0 with h|h
  · rwa [R.deriv_Gi_low i h]
  exact (R.deriv_Gi_strict i ⟨h, hy.le.trans (R.u_mem i hl).2⟩
    (R.u_mem i hl) hy).trans_eq (R.deriv_at_u i hl)

theorem price_lt_deriv {l y : ℝ} (hl : l ∈ R.prices)
    (hp : l < R.H i) (hy : R.u i l < y) : l < deriv (R.Gi i) y := by
  rcases le_total (R.endpoint i) y with h|h
  · rwa [R.deriv_Gi_high i h]
  exact (R.deriv_at_u i hl).symm.trans_lt (R.deriv_Gi_strict i (R.u_mem i hl)
    ⟨(R.u_mem i hl).1.trans hy.le, h⟩ hy)

theorem u_pos {h : ℝ} (hh : h ∈ R.rates) : 0 < R.u i h := by
  have hp := R.price_mem i (R.price_of_rate hh)
  rw [← R.u_left i]
  exact R.u_strict i (left_mem_Icc.mpr (hp.1.trans hp.2)) hp
    ((neg_lt_zero.mpr (R.positive i).2.2).trans hh.1)

theorem u_support {l : ℝ} (hl : l ∈ R.prices) (y : ℝ) :
    R.Gi i (R.u i l) + l * (y - R.u i l) ≤ R.Gi i y := by
  have hd := (R.diff_Gi i (R.u i l)).hasDerivAt
  rw [R.deriv_at_u i hl] at hd
  exact support_line (R.convex_Gi i) hd y

theorem u_min {h : ℝ} (hh : h ∈ R.rates) (y : ℝ) :
    R.Gi i (R.u i h) - h * R.u i h ≤ R.Gi i y - h * y ∧
      (R.Gi i (R.u i h) - h * R.u i h = R.Gi i y - h * y → R.u i h ≤ y) := by
  have hp := R.price_of_rate hh
  constructor
  · linarith [R.u_support i hp y]
  intro he
  have hd := deriv_of_support (R.diff_Gi i y).hasDerivAt (l := h)
    (fun z => by linarith [R.u_support i hp z])
  exact le_of_not_gt fun hy => (R.deriv_lt_price i hp
    ((neg_lt_zero.mpr (R.positive i).2.2).trans hh.1) hy).ne hd

theorem hasDerivAt_phi (h v : ℝ) :
    HasDerivAt (R.phi h i) (h - deriv (R.Gi i) (R.u i h - v)) v := by
  have hd := ((R.diff_Gi i (R.u i h - v)).hasDerivAt.comp v
    ((hasDerivAt_id' v).const_sub (R.u i h))).sub_const (R.Gi i (R.u i h))
  convert hd.add ((hasDerivAt_id' v).const_mul h) using 1
  · rfl
  · ring

theorem deriv_phi (h v : ℝ) :
    deriv (R.phi h i) v = h - deriv (R.Gi i) (R.u i h - v) := (R.hasDerivAt_phi i h v).deriv

theorem diff_phi (h : ℝ) : Differentiable ℝ (R.phi h i) :=
  fun v => (R.hasDerivAt_phi i h v).differentiableAt

@[fun_prop] theorem cont_phi (h : ℝ) : Continuous (R.phi h i) := (R.diff_phi i h).continuous

theorem convex_phi (h : ℝ) : ConvexOn ℝ univ (R.phi h i) := by
  apply Monotone.convexOn_univ_of_deriv (R.diff_phi i h)
  intro x y hxy
  rw [R.deriv_phi, R.deriv_phi]
  exact sub_le_sub_left (R.deriv_Gi_mono i (sub_le_sub_left hxy _)) _

theorem phi_strict {h : ℝ} (hh : h ∈ R.rates) :
    StrictMonoOn (R.phi h i) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (R.cont_phi i h).continuousOn
  intro v hv
  rw [interior_Ici] at hv
  rw [R.deriv_phi, sub_pos]
  exact R.deriv_lt_price i (R.price_of_rate hh)
    ((neg_lt_zero.mpr (R.positive i).2.2).trans hh.1) (sub_lt_self _ hv)

theorem strict_phi {h : ℝ} (hh : h ∈ R.rates) :
    StrictConvexOn ℝ (Icc 0 (R.u i h)) (R.phi h i) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) (R.cont_phi i h).continuousOn
  have hm : MapsTo (fun x => R.u i h - x) (interior (Icc 0 (R.u i h)))
      (Icc 0 (R.endpoint i)) := fun _ hx =>
    ⟨sub_nonneg.mpr (interior_subset hx).2, (sub_le_self _ (interior_subset hx).1).trans
      (R.u_mem i (R.price_of_rate hh)).2⟩
  intro x hx y hy hxy
  rw [R.deriv_phi, R.deriv_phi]
  exact sub_lt_sub_left (R.deriv_Gi_strict i (hm hy) (hm hx)
    (sub_lt_sub_left hxy _)) _

@[simp] theorem phi_zero (h : ℝ) : R.phi h i 0 = 0 := by simp [phi]

theorem phi_nonneg {h : ℝ} (hh : h ∈ R.rates) (v : ℝ) : 0 ≤ R.phi h i v := by
  unfold phi
  linarith [R.u_support i (R.price_of_rate hh) (R.u i h - v)]

theorem quantile : R.quantileGoal :=
  fun j => ⟨fun y => ⟨R.integrable_loss j y, R.Gi_nonneg j y, R.hasDerivAt_Gi j y⟩,
    R.convex_Gi j, R.strict_Gi j, R.coercive_Gi j, R.cont_u j, R.u_strict j, R.u_left j,
    R.u_right j, fun _ => R.u_inverse j, fun h hh => ⟨R.u_min j hh, R.convex_phi j h,
      R.phi_strict j hh, R.strict_phi j hh, R.phi_zero j h, fun v =>
        ⟨R.phi_nonneg j hh v, R.hasDerivAt_phi j h v⟩⟩⟩

end OWMR.Retail
