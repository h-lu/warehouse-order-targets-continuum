module

public import Solution.Split

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {h : ℝ}

theorem deriv_m (hh : h ∈ R.rates) (b : ℝ) :
    deriv (R.m h) b = -deriv R.G (R.U h - max b 0) := (R.hasDerivAt_m hh b).deriv

theorem diff_m (hh : h ∈ R.rates) : Differentiable ℝ (R.m h) :=
  fun b => (R.hasDerivAt_m hh b).differentiableAt

theorem cont_m (hh : h ∈ R.rates) : Continuous (R.m h) := (R.diff_m hh).continuous

theorem cont_deriv_m (hh : h ∈ R.rates) : Continuous (deriv (R.m h)) := by
  rw [funext (R.deriv_m hh)]
  fun_prop

theorem deriv_m_mono (hh : h ∈ R.rates) : Monotone (deriv (R.m h)) := by
  intro x y hxy
  rw [R.deriv_m hh, R.deriv_m hh]
  exact neg_le_neg (R.deriv_G_mono (sub_le_sub_left (max_le_max hxy le_rfl) _))

theorem convex_m (hh : h ∈ R.rates) : ConvexOn ℝ univ (R.m h) :=
  Monotone.convexOn_univ_of_deriv (R.diff_m hh) (R.deriv_m_mono hh)

theorem deriv_m_strict (hh : h ∈ R.rates) :
    StrictMonoOn (deriv (R.m h)) (Icc 0 (R.U h - R.U (-R.Pmin))) := by
  intro x hx y hy hxy
  have hle := R.U_strict.monotoneOn (R.price_of_rate hh) R.price_high hh.2
  rw [R.deriv_m hh, R.deriv_m hh, max_eq_left hx.1, max_eq_left hy.1]
  exact neg_lt_neg (R.deriv_G_strict
    ⟨le_sub_comm.mpr hy.2, (sub_le_self _ hy.1).trans hle⟩
    ⟨le_sub_comm.mpr hx.2, (sub_le_self _ hx.1).trans hle⟩ (sub_lt_sub_left hxy _))

theorem turn_lt (h : ℝ) : R.turn h < R.U h - R.U (-R.Pmin) :=
  sub_lt_sub_left (R.U_strict R.price_low R.zero_price (neg_lt_zero.mpr R.Pmin_pos)) _

theorem deriv_turn (hh : h ∈ R.rates) : deriv (R.m h) (R.turn h) = 0 := by
  rw [R.deriv_m hh, max_eq_left (R.turn_pos hh).le, turn, sub_sub_cancel,
    R.deriv_G_U R.zero_price, neg_zero]

theorem deriv_m_neg (hh : h ∈ R.rates) {x : ℝ} (hx : x < R.turn h) :
    deriv (R.m h) x < 0 := by
  rcases le_total x 0 with h0|h0
  · rw [R.deriv_m hh, max_eq_right h0, sub_zero, R.deriv_G_U (R.price_of_rate hh)]
    exact neg_lt_zero.mpr hh.1
  exact (R.deriv_m_strict hh ⟨h0,hx.le.trans (R.turn_lt h).le⟩
    ⟨(R.turn_pos hh).le, (R.turn_lt h).le⟩ hx).trans_eq (R.deriv_turn hh)

theorem deriv_m_pos (hh : h ∈ R.rates) {x : ℝ} (hx : R.turn h < x) :
    0 < deriv (R.m h) x := by
  rw [R.deriv_m hh, max_eq_left ((R.turn_pos hh).trans hx).le, neg_pos]
  exact R.deriv_G_lt R.zero_price (neg_lt_zero.mpr R.Pmin_pos) (sub_lt_comm.mp hx)

theorem coercive_m (hh : h ∈ R.rates) : Tendsto (R.m h) (cocompact ℝ) atTop :=
  convex_coercive (R.convex_m hh) (R.diff_m hh 0).hasDerivAt
    (R.diff_m hh _).hasDerivAt (R.deriv_m_neg hh (R.turn_pos hh))
    (R.deriv_m_pos hh (R.turn_lt h))

theorem scalar : R.scalarGoal :=
  fun h hh => ⟨fun b => ⟨fun _ => R.m_le hh, fun _ => R.split_sum hh, R.m_formula hh b,
    R.m_nonneg hh b, R.hasDerivAt_m hh b⟩, R.convex_m hh, R.coercive_m hh, R.turn_pos hh,
    R.deriv_turn hh, R.deriv_m_strict hh, R.greedy h, (R.cont_greedy h).measurable,
    R.greedy_split hh, fun _ hb _ => R.split_unique hh (R.middle_turn hh hb).1,
    R.greedy_strict hh⟩

end OWMR.Retail
