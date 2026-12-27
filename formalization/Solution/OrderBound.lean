module

public import Solution.ZeroOrders

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {V : R.State L → ℝ} {h β m c d : ℝ}
  {s : R.State L} {a : R.Action}

theorem Stage.order_bound (H : R.Stage h β (fun s => c + V s) V)
    (hβ : 0 < β) {P : ℝ} (hp : 0 ≤ P)
    (hb : ∀ s t, R.Reduced s → R.Reduced t → P < R.front s → ‖t.2‖ ≤ R.volumeCap L →
      V t + 1 ≤ V s)
    (hs : R.Reduced s) (ha : R.Allowed s a) (he : c + V s = R.dp h β V s a) :
    a.2 ≤ P := by
  by_contra! ht
  have hw (k : ℕ) (x y : R.State L) (hr : R.Replaced a.2 k x y) :
      V y + β^k ≤ V x := by
    induction k generalizing x y with
    | zero =>
      rw [pow_zero]
      exact hb _ _ hr.left hr.right (ht.trans_le hr.finish.1) hr.finish.2
    | succ k ih =>
      obtain ⟨b,hb,he⟩ := H.eq _ hr.left
      have hle := R.dp_compare hβ.le (H.integrable _ hr.right _ (hr.allowed hb))
        (H.integrable _ hr.left _ hb) (h := h) (c := 0) (m := β^k) (by simp [cost,hr.front])
        (fun _ hD => ih _ _ (hr.step hb hD))
      rw [zero_add,← he] at hle
      have hl := H.le _ hr.right _ (hr.allowed hb)
      rw [pow_succ']
      linarith
  have he' := R.start_zero hs ha (hp.trans ht.le)
  have hle := R.dp_compare hβ.le (H.integrable _ hs _ he') (H.integrable _ hs _ ha)
    (h := h) (c := 0) (m := β^((L:ℕ)-1)) (by rw [add_zero]; exact le_rfl)
    (fun _ hD => hw _ _ _ (R.replaced_start hs ha (hp.trans ht.le) hD))
  rw [zero_add,← he] at hle
  linarith [H.le _ hs _ he',mul_pos hβ (pow_pos hβ ((L:ℕ)-1))]

variable (R)

/-- Once the stage cost is bounded by the relative value plus the trial gain,
one bound works for all minimizing actions and all discounts under consideration. -/
theorem bounded_orders {S : ℝ → ℝ} (hh : h ∈ R.rates) (hd : (min h R.Pmin)⁻¹ ≤ d)
    (hS : ∀ B, 0 ≤ B → 0 ≤ S B)
    (hs : ∀ B, 0 ≤ B → ∀ s, R.Reduced s → ‖s.2‖ ≤ B → V s - m ≤ S B)
    (H : R.Stage h β (fun s => c + V s) V)
    (hc : ∀ s, R.Reduced s → ∀ a, R.Allowed s a → c + V s = R.dp h β V s a →
      R.cost h s a ≤ V s - m + R.trialGain L)
    (hβ : 0 < β) {s} (hr : R.Reduced s) {a} (ha : R.Allowed s a)
    (he : c + V s = R.dp h β V s a) :
    R.ActionBounds (R.totalEnd + d * (S (R.volumeCap L) + 1 + R.trialGain L))
      (fun B => R.totalEnd + d * (S B + R.trialGain L)) s a := by
  have hd' := (inv_pos.mpr (lt_min hh.1 R.Pmin_pos)).le.trans hd
  have hL := (R.volumeCap_pos L).le
  refine ⟨H.strict_floor hh hβ hr ha he,H.order_bound hβ
    (add_nonneg R.totalEnd_nonneg (mul_nonneg hd'
      (add_nonneg (add_nonneg (hS _ hL) zero_le_one) (R.trial_pos L).le))) ?_ hr ha he,?_⟩
  · intro x y hx hy hx' hy'
    obtain ⟨b,hb,he'⟩ := H.eq _ hx
    by_contra! hn
    have hcost : R.cost h x b ≤ S (R.volumeCap L) + 1 + R.trialGain L := by
      linarith [hc x hx b hb he',hs _ hL y hy hy']
    exact hx'.not_ge ((le_abs_self _).trans (R.action_bound (q := (x,b)) hh hb hd hcost).2)
  · intro B hB
    exact (R.action_bound (q := (s,a)) hh ha hd ((hc s hr a ha he).trans
      (add_le_add_left (hs B ((norm_nonneg _).trans hB) s hr hB) _))).1

theorem discountBounds_proof : R.discountBoundsGoal := by
  intro L I hI
  obtain ⟨d,hd,hc⟩ := hI.coercive
  choose S hS hspan using fun B => R.span_bound L B d
  have hg := R.trial_pos L
  have hp := add_pos_of_nonneg_of_pos R.totalEnd_nonneg (mul_pos hd
    (add_pos (add_pos_of_nonneg_of_pos (hS (R.volumeCap L)) one_pos) hg))
  refine ⟨R.trialGain L,_,S,fun B => R.totalEnd + d * (S B + R.trialGain L),hp,hg,?_⟩
  intro h hh β hb m V H
  have hr := hI.rate hh
  have hβ : β ∈ Ico 0 1 := ⟨by linarith [hb.1],hb.2⟩
  have hΓ := R.trial_bound hr hβ H
  have hs := fun B => hspan B h hr (hc _ hh) β hβ m V H
  have h0 : R.Stage h β (fun s => 0 + V s) V := by simpa using H.stage
  refine ⟨hΓ,fun B _ => hs B, fun s h' a ha he =>
    R.bounded_orders (S := S) hr (hc _ hh) (fun _ _ => hS _) (m := m)
      (fun B _ s h' hb' => (hs B s h' hb').2) h0 ?_ (by linarith [hb.1]) h' ha (by simpa using he)⟩
  intro x hx b h' he'
  exact (H.cost_le hβ.1 hx h' (by simpa using he')).trans (add_le_add_right hΓ _)

end OWMR.Retail
