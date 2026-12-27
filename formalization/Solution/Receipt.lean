module

public import Solution.Scalar

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {h : ℝ} {L : ℕ}

theorem integrable_m_X (hh : h ∈ R.rates) (L : ℕ) (a : ℝ) :
    Integrable (fun w => R.m h (a + R.X L w)) (R.words L) :=
  R.words_integrable ((R.cont_m hh).comp (continuous_const.add (R.cont_X _)))

theorem integrable_deriv_m_X (hh : h ∈ R.rates) (L : ℕ) (a : ℝ) :
    Integrable (fun w => deriv (R.m h) (a + R.X L w)) (R.words L) :=
  R.words_integrable ((R.cont_deriv_m hh).comp (continuous_const.add (R.cont_X _)))

theorem receipt_nonneg (hh : h ∈ R.rates) (L : ℕ) (a : ℝ) :
    0 ≤ R.receipt L h a := integral_nonneg fun _ => R.m_nonneg hh _

theorem hasDerivAt_receipt (hh : h ∈ R.rates) (L : ℕ) (a : ℝ) :
    HasDerivAt (R.receipt L h) (∫ w, deriv (R.m h) (a + R.X L w) ∂R.words L) a := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x w => R.m h (x + R.X L w))
    (F' := fun x w => deriv (R.m h) (x + R.X L w))
    (bound := fun _ => R.Hmin + R.Pmin) univ_mem
    (Eventually.of_forall fun x => (R.integrable_m_X hh L x).aestronglyMeasurable)
    (R.integrable_m_X hh L a) (R.integrable_deriv_m_X hh L a).aestronglyMeasurable
    ?_ (integrable_const _) ?_).2
  · filter_upwards with w x _
    rw [R.deriv_m hh, norm_neg]
    exact R.deriv_G_bound _
  · filter_upwards with w x _
    simpa only [mul_one, Function.comp_def] using! (R.diff_m hh (x + R.X L w)).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const (R.X L w))

theorem diff_receipt (hh : h ∈ R.rates) (L : ℕ) : Differentiable ℝ (R.receipt L h) :=
  fun a => (R.hasDerivAt_receipt hh L a).differentiableAt

theorem deriv_receipt (hh : h ∈ R.rates) (L : ℕ) (a : ℝ) :
    deriv (R.receipt L h) a = ∫ w, deriv (R.m h) (a + R.X L w) ∂R.words L :=
  (R.hasDerivAt_receipt hh L a).deriv

theorem cont_deriv_receipt (hh : h ∈ R.rates) (L : ℕ) :
    Continuous (deriv (R.receipt L h)) := by
  rw [funext (R.deriv_receipt hh L)]
  apply continuous_of_dominated (bound := fun _ => R.Hmin + R.Pmin)
    (fun a => (R.integrable_deriv_m_X hh L a).aestronglyMeasurable) _
    (integrable_const _)
  · exact Eventually.of_forall fun w => (R.cont_deriv_m hh).comp
      (continuous_id.add continuous_const)
  intro a
  filter_upwards with w
  rw [R.deriv_m hh, norm_neg]
  exact R.deriv_G_bound _

theorem deriv_receipt_mono (hh : h ∈ R.rates) (L : ℕ) :
    Monotone (deriv (R.receipt L h)) := by
  intro x y hxy
  rw [R.deriv_receipt hh, R.deriv_receipt hh]
  exact integral_mono (R.integrable_deriv_m_X hh L x) (R.integrable_deriv_m_X hh L y)
    (fun _ => R.deriv_m_mono hh (add_le_add_left hxy _))

theorem convex_receipt (hh : h ∈ R.rates) (L : ℕ) : ConvexOn ℝ univ (R.receipt L h) :=
  Monotone.convexOn_univ_of_deriv (R.diff_receipt hh L) (R.deriv_receipt_mono hh L)

theorem deriv_edge (hh : h ∈ R.rates) (L : ℕ) :
    deriv (R.receipt L h) (R.edge L) = -R.B L h := by
  rw [R.deriv_receipt hh]
  simp_rw [R.deriv_m hh, integral_neg]
  rfl

theorem receipt_negative (hh : h ∈ R.rates) (hL : 0 < L) :
    deriv (R.receipt L h) (R.turn h - (L : ℝ) * R.total) < 0 := by
  let a := R.turn h - (L : ℝ)*R.total
  have hp := mul_pos (Nat.cast_pos.mpr hL : 0 < (L : ℝ)) R.total_pos
  obtain ⟨w,hw,he⟩ := R.X_surj (L := L) (left_mem_Icc.mpr hp.le)
  have hle : (fun w => deriv (R.m h) (a + R.X L w)) ≤ᵐ[R.words L] fun _ => (0 : ℝ) := by
    filter_upwards [R.words_ae L] with v hv
    exact (R.deriv_m_mono hh (show a + R.X L v ≤ R.turn h from
      by unfold a; linarith [(R.X_mem L hv).2])).trans (R.deriv_turn hh).le
  have hl := integral_strict_support (R.integrable_deriv_m_X hh L a) (integrable_const _) hle
    ((R.cont_deriv_m hh).comp (continuous_const.add (R.cont_X L))) continuous_const hw
    (R.deriv_m_neg hh (by rw [he, add_zero]; exact sub_lt_self _ hp))
  rw [R.deriv_receipt hh]
  simpa [a] using hl

theorem receipt_positive (hh : h ∈ R.rates) (hL : 0 < L) :
    0 < deriv (R.receipt L h) (R.turn h) := by
  have hp := mul_pos (Nat.cast_pos.mpr hL : 0 < (L : ℝ)) R.total_pos
  obtain ⟨w,hw,he⟩ := R.X_surj (L := L) (right_mem_Icc.mpr hp.le)
  have hle : (fun _ => (0 : ℝ)) ≤ᵐ[R.words L] fun w => deriv (R.m h) (R.turn h + R.X L w) := by
    filter_upwards [R.words_ae L] with v hv
    exact (R.deriv_turn hh).ge.trans (R.deriv_m_mono hh (le_add_of_nonneg_right (R.X_mem L hv).1))
  have hl := integral_strict_support (integrable_const _) (R.integrable_deriv_m_X hh L _)
    hle continuous_const ((R.cont_deriv_m hh).comp (continuous_const.add (R.cont_X L))) hw
    (R.deriv_m_pos hh (by rw [he]; exact lt_add_of_pos_right _ hp))
  rw [R.deriv_receipt hh]
  simpa using hl

/-- At a coordinate whose receipt window reaches the scalar turn,
a single support word gives strict separation from every higher coordinate. -/
theorem receipt_separate (hh : h ∈ R.rates) {a : ℝ}
    (ha : a ∈ Icc (R.turn h - (L : ℝ)*R.total) (R.turn h)) {x : ℝ} (hx : a < x) :
    deriv (R.receipt L h) a < deriv (R.receipt L h) x := by
  obtain ⟨w,hw,he⟩ := R.X_surj (L := L) (x := R.turn h - a)
    ⟨sub_nonneg.mpr ha.2, sub_le_comm.mp ha.1⟩
  rw [R.deriv_receipt hh, R.deriv_receipt hh]
  apply integral_strict_support (R.integrable_deriv_m_X hh L _) (R.integrable_deriv_m_X hh L _)
    (Eventually.of_forall fun v => R.deriv_m_mono hh (add_le_add_left hx.le _))
    ((R.cont_deriv_m hh).comp (continuous_const.add (R.cont_X L)))
    ((R.cont_deriv_m hh).comp (continuous_const.add (R.cont_X L))) hw
  rw [he, add_sub_cancel, R.deriv_turn hh]
  exact R.deriv_m_pos hh (by linarith)

theorem root_receipt (hh : h ∈ R.rates) (hL : 0 < L) :
    ∃ a, R.BestReceipt L h a ∧ (∀ x, deriv (R.receipt L h) x = 0 ↔ x = a) ∧
      a < R.turn h ∧ R.turn h < a + (L : ℝ) * R.total ∧
      (a ≤ R.edge L ↔ h ≤ R.threshold L) ∧ (a = R.edge L ↔ R.B L h = 0) := by
  have hneg := R.receipt_negative hh hL
  have hpos := R.receipt_positive hh hL
  let f := R.receipt L h
  have hm := R.deriv_receipt_mono hh L
  have hp := mul_pos (Nat.cast_pos.mpr hL : 0 < (L : ℝ)) R.total_pos
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (sub_le_self (R.turn h) hp.le)
    (R.cont_deriv_receipt hh L).continuousOn ⟨hneg.le,hpos.le⟩
  have hlt : a < R.turn h := hm.reflect_lt (he.trans_lt hpos)
  have hgt : R.turn h - (L : ℝ)*R.total < a := hm.reflect_lt (hneg.trans_eq he.symm)
  have above (x : ℝ) (hx : a < x) : 0 < deriv f x :=
    he.symm.trans_lt (R.receipt_separate hh ha hx)
  have below (x : ℝ) (hx : x < a) : deriv f x < 0 := by
    rcases le_total x (R.turn h - (L : ℝ)*R.total) with hl|hl
    · exact (hm hl).trans_lt hneg
    exact (R.receipt_separate hh ⟨hl, hx.le.trans ha.2⟩ hx).trans_eq he
  have hz (x : ℝ) : deriv f x = 0 ↔ x = a := by
    refine ⟨fun e => le_antisymm (le_of_not_gt fun h => (above x h).ne' e)
      (le_of_not_gt fun h => (below x h).ne e), ?_⟩
    rintro rfl
    exact he
  have hmin (x : ℝ) : f a ≤ f x := by
    have hs := support_line (R.convex_receipt hh L) (R.diff_receipt hh L a).hasDerivAt x
    simpa [he] using hs
  refine ⟨a, ?_, hz, hlt, sub_lt_iff_lt_add.mp hgt, ?_, ?_⟩
  · intro x
    refine ⟨hmin x, fun e => (hz x).mp ?_⟩
    have hmin' : IsMinOn f univ x := fun y _ => e.le.trans (hmin y)
    exact (hmin'.isLocalMin univ_mem).hasDerivAt_eq_zero (R.diff_receipt hh L x).hasDerivAt
  · have hle : a ≤ R.edge L ↔ 0 ≤ deriv f (R.edge L) :=
      ⟨fun h => he.ge.trans (hm h), fun h =>
        le_of_not_gt fun h' => (below _ h').not_ge h⟩
    have hc : h ≤ R.threshold L ↔ R.B L h ≤ 0 := by
      rw [← show h ∈ Ioc 0 (R.threshold L) ↔ h ≤ R.threshold L from
        ⟨fun k => k.2, fun k => ⟨hh.1,k⟩⟩, ← (R.cutoff hL).2.1]
      exact ⟨fun k => k.2, fun k => ⟨hh,k⟩⟩
    rw [hle, hc, show deriv f (R.edge L) = -R.B L h from R.deriv_edge hh L, neg_nonneg]
  · rw [eq_comm, ← hz, show deriv f (R.edge L) = -R.B L h from R.deriv_edge hh L, neg_eq_zero]

theorem receipt_analysis : R.receiptGoal := by
  intro L hL h hh
  exact ⟨R.convex_receipt hh L, convex_coercive (R.convex_receipt hh L)
    (R.diff_receipt hh L _).hasDerivAt (R.diff_receipt hh L _).hasDerivAt
    (R.receipt_negative hh hL) (R.receipt_positive hh hL),
    fun a => ⟨R.integrable_m_X hh L a, R.integrable_deriv_m_X hh L a,
      R.receipt_nonneg hh L a, R.hasDerivAt_receipt hh L a⟩, R.deriv_edge hh L,
    R.root_receipt hh hL⟩

end OWMR.Retail
