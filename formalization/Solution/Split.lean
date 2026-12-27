module

public import Solution.Allocation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {h b : ℝ}

theorem turn_pos (hh : h ∈ R.rates) : 0 < R.turn h :=
  sub_pos.mpr (R.U_strict R.zero_price (R.price_of_rate hh) hh.1)

theorem split_sum (hh : h ∈ R.rates) {v : R.Vec} (hv : R.Split h b v) :
    ∑ i, v i = max b 0 := by
  have hs := hv.2.2
  rw [R.m_formula hh] at hs
  rcases lt_or_ge 0 b with hb|hb
  · rw [max_eq_left hb.le, max_eq_right (neg_nonpos.mpr hb.le), mul_zero, add_zero] at hs
    rw [max_eq_left hb.le]
    apply le_antisymm _ hv.2.1
    by_contra! he
    have hl := R.deriv_G_lt (R.price_of_rate hh) ((neg_lt_zero.mpr R.Pmin_pos).trans hh.1)
      (sub_lt_self _ hb)
    have hlt := mul_lt_mul_of_pos_right hl (sub_pos.mpr he)
    linarith [R.G_support (R.U h - b) (R.U h - ∑ i, v i), R.G_allocation_le h b v]
  rw [max_eq_right hb, max_eq_left (neg_nonneg.mpr hb), sub_zero, ← R.ref_eq hh] at hs
  unfold allocationCost at hs
  have h0 : ∑ i, R.phi h i (v i) = 0 := by linarith
  have he : ∀ i, v i = 0 := by
    intro i
    apply le_antisymm _ (hv.1 i)
    by_contra! hpos
    have hlt := R.phi_strict i hh (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show v i ∈ Ici 0 from hpos.le) hpos
    rw [R.phi_zero] at hlt
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => R.phi h j (v j))
      (fun j _ => R.phi_nonneg j hh _) (Finset.mem_univ i)
    exact (h0 ▸ (hlt.trans_le h) : (0 : ℝ) < 0).false
  simp [he, hb]

theorem split_pool (hh : h ∈ R.rates) {v : R.Vec} (hv : R.Split h b v) :
    R.Pooled (R.U h - max b 0) (fun i => R.u i h - v i) := by
  have hs := R.split_sum hh hv
  have ha := hv.2.2
  rw [R.allocation_identity, hs, R.m_formula hh] at ha
  have he : max b 0 - b = max (-b) 0 := by
    rcases le_total 0 b with h|h <;> simp [h]
  rw [he] at ha
  exact ⟨(R.sum_positions h v).trans (by rw [hs]), add_right_cancel ha⟩

theorem split_unique (hh : h ∈ R.rates) (hb : R.U (-R.Pmin) ≤ R.U h - max b 0)
    {v : R.Vec} (hv : R.Split h b v) : v = R.greedy h b := by
  have hu := R.U_strict.monotoneOn (R.price_of_rate hh) R.price_high hh.2
  have ht : R.U h - max b 0 ≤ R.U R.Hmin :=
    (sub_le_self _ (le_max_right _ _)).trans hu
  obtain ⟨l, hl, he⟩ := R.U_range ⟨hb,ht⟩
  have h1 := R.split_pool hh hv
  have h2 := R.greedy_pooled hh b
  rw [← he] at h1 h2
  have h3 := (R.pooled_unique hl h1).trans (R.pooled_unique hl h2).symm
  funext i
  exact sub_right_injective (congrFun h3 i)

theorem middle_turn (hh : h ∈ R.rates) (hb : b ≤ R.turn h) :
    R.U h - max b 0 ∈ Icc (R.U (-R.Pmin)) (R.U R.Hmin) := by
  have h0 := R.U_strict.monotoneOn R.price_low R.zero_price R.zero_price.1
  have h1 := R.U_strict.monotoneOn (R.price_of_rate hh) R.price_high hh.2
  exact ⟨h0.trans (le_sub_comm.mpr (max_le hb (R.turn_pos hh).le)),
    (sub_le_self _ (le_max_right _ _)).trans h1⟩

theorem greedy_strict (hh : h ∈ R.rates) (i : Fin R.n) :
    StrictMonoOn (fun b => R.greedy h b i) (Icc 0 (R.turn h)) := by
  intro x hx y hy hxy
  have hu := R.middle_turn hh hx.2
  have hv := R.middle_turn hh hy.2
  simp only [greedy]
  rw [R.assignment_eq hu.1, R.assignment_eq hv.1]
  apply sub_lt_sub_left
  apply R.u_strict i (R.price_mem i (R.deriv_G_mem _)) (R.price_mem i (R.deriv_G_mem _))
  apply R.deriv_G_strict hv hu
  rw [max_eq_left hy.1, max_eq_left hx.1]
  exact sub_lt_sub_left hxy _

theorem m_upper (hh : h ∈ R.rates) (b : ℝ) : R.m h b ≤ R.G (R.U h - b) := by
  obtain ⟨x,hx⟩ := (R.pool_facts (R.U h-b)).1
  let v : R.Vec := fun i => R.u i h - x i
  have hv : ∑ i, v i = b := by
    unfold v
    rw [R.sum_positions, hx.1, sub_sub_cancel]
  apply le_trans (R.m_le hh hv.ge)
  rw [R.allocation_identity, hv, sub_self, mul_zero, add_zero]
  simp only [v, sub_sub_cancel, hx.2, le_rfl]

theorem m_support (hh : h ∈ R.rates) (hb : 0 ≤ b) (y : ℝ) :
    R.m h b + -deriv R.G (R.U h - b) * (y-b) ≤ R.m h y := by
  rw [R.m_formula hh, R.m_formula hh, max_eq_left hb, max_eq_right (neg_nonpos.mpr hb),
    mul_zero, add_zero]
  have hg := R.G_support (R.U h - b) (R.U h - max y 0)
  rcases le_total 0 y with hy|hy
  · rw [max_eq_left hy] at hg
    rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
    linarith
  rw [max_eq_right hy] at hg
  rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
  have hd := (R.deriv_G_mono (sub_le_self (R.U h) hb)).trans
    (R.deriv_G_U (R.price_of_rate hh)).le
  linarith [mul_le_mul_of_nonneg_right hd (neg_nonneg.mpr hy)]

theorem hasDerivAt_m (hh : h ∈ R.rates) (b : ℝ) :
    HasDerivAt (R.m h) (-deriv R.G (R.U h - max b 0)) b := by
  rcases lt_or_ge b 0 with hb|hb
  · rw [max_eq_right hb.le, sub_zero, R.deriv_G_U (R.price_of_rate hh)]
    have hd := (((hasDerivAt_id' b).neg.const_mul h).const_add (R.G (R.U h)))
    rw [mul_neg, mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hb] with y hy
    rw [R.m_formula hh, max_eq_right hy.le, sub_zero, max_eq_left (neg_nonneg.mpr hy.le)]
    rfl
  rw [max_eq_left hb]
  have hd := (R.diff_G (R.U h - b)).hasDerivAt.comp b
    ((hasDerivAt_id' b).const_sub (R.U h))
  rw [mul_neg, mul_one] at hd
  refine deriv_sandwich hd (R.m_support hh hb) ?_
  intro y
  change _ ≤ R.G (R.U h - y) - R.G (R.U h - b)
  rw [R.m_formula hh b, max_eq_left hb, max_eq_right (neg_nonpos.mpr hb), mul_zero, add_zero]
  exact sub_le_sub_right (R.m_upper hh y) _

end OWMR.Retail
