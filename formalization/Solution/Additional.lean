module

public import Solution.FinitePrefix

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {D : R.Vec}
    {h b : ℝ} {F : ℕ → R.State L → ℝ} {n : ℕ}

theorem split_shrinks (hb : b ≤ R.edge (n+1)) (hd : D ∈ R.box) (ha : 0 ≤ a.1) :
    b + ∑ i, D i ≤ R.edge n ∧
      (n = 0 → ∀ i, b + ∑ j, D j ≤ (a.1 + D) i) := by
  simp only [edge,Nat.cast_add,Nat.cast_one] at hb ⊢
  refine ⟨by linarith [R.sum_le_total hd],?_⟩
  rintro rfl i
  have hx : R.A i - D i ≤ R.total - ∑ j, D j := by
    simpa only [Pi.sub_apply,Finset.sum_sub_distrib,total] using
      R.coord_le_sum (sub_nonneg.mpr hd.2) i
  rw [Pi.add_apply]
  simp only [Nat.cast_zero] at hb
  linarith [R.d_le i,show 0 ≤ a.1 i from ha i]

/-- Cost of adding one date to the finite dispatch horizon. -/
def Additional (h : ℝ) (F : ℕ → R.State L → ℝ) (n : ℕ) (s : R.State L) (b : ℝ) :=
  R.receipt n h b ≤ F (n+1) s - F n s ∧
  (b ≤ R.edge n → (n = 0 → ∀ i, b ≤ s.1 i) → F (n+1) s - F n s = R.receipt n h b)

theorem FiniteValues.extra_step {R : Retail} {s : R.State L} {a : R.Action}
    {F : ℕ → R.State L → ℝ} (H : R.FiniteValues h 1 F) (hh : h ∈ R.rates)
    (hs : R.Reduced s) (ha : R.Allowed s a)
    (he : ∀ D ∈ R.box, R.Additional h F n (R.nextState s a D) (b + ∑ i, D i)) :
    R.receipt (n+1) h b ≤ R.objective h (F (n+1)) s a - R.objective h (F n) s a ∧
      (b ≤ R.edge (n+1) →
       R.objective h (F (n+1)) s a - R.objective h (F n) s a = R.receipt (n+1) h b) := by
  have hc : R.receipt (n+1) h b = ∫ D, R.receipt n h (b + ∑ i, D i) ∂R.day :=
    R.convolve_succ (R.cont_m hh) n b
  have h₁ := H.int (n+1) hs ha
  have h₂ := H.int n hs ha
  rw [hc,objective,objective,add_sub_add_left_eq_sub,← integral_sub h₁ h₂]
  refine ⟨integral_mono_ae (R.day_integrable ((R.diff_receipt hh n).continuous.comp
    (by fun_prop))) (h₁.sub h₂) (R.day_ae.mono fun _ hd => (he _ hd).1),fun hb => ?_⟩
  apply integral_congr_ae
  filter_upwards [R.day_ae] with D hd
  obtain ⟨h₃,h₄⟩ := R.split_shrinks (a := a) hb hd ha.2
  exact (he _ hd).2 h₃ h₄

theorem FiniteValues.additional {R : Retail} {F : ℕ → R.State L → ℝ}
    (H : R.FiniteValues h 1 F) (hh : h ∈ R.rates) (hn : n < (L:ℕ))
    {s : R.State L} (hs : R.Reduced s) : R.Additional h F n s (s.2 ⟨n,hn⟩) := by
  induction n generalizing s with
  | zero =>
    have he : R.receipt 0 h (R.front s) = R.m h (R.front s) :=
      congrFun (R.convolve_zero (R.m h)) _
    change R.Additional h F 0 s (R.front s)
    rw [Additional,H.zero hs,sub_zero,he]
    have hl : R.m h (R.front s) ≤ F 1 s := by
      obtain ⟨a,ha,h⟩ := H.eq 0 hs
      rw [h,H.objective_zero hs ha]
      exact R.m_le hh ha.1.1.1
    refine ⟨hl,fun _ hb => le_antisymm ?_ hl⟩
    have hg := R.greedy_split hh (R.front s)
    have ha : R.Allowed s (R.greedy h (R.front s),R.back s) :=
      ⟨⟨⟨hg.2.1,le_rfl⟩,R.split_fits hh hg hs.2 (hb rfl)⟩,hg.1⟩
    exact (H.le 0 hs ha).trans_eq ((H.objective_zero hs ha).trans hg.2.2)
  | succ n ih =>
    have hi : n < (L:ℕ) := by omega
    have he (a) (ha : R.Allowed s a) := H.extra_step hh hs ha
      (n := n) (b := s.2 ⟨n+1,hn⟩) (fun D hD => by
        simpa only [nextState,dite_eq_left hn] using ih hi (R.next_reduced hs ha hD))
    have hl : R.receipt (n+1) h (s.2 ⟨n+1,hn⟩) ≤ F (n+1+1) s - F (n+1) s := by
      obtain ⟨a,ha,h⟩ := H.eq (n+1) hs
      linarith [(he a ha).1,H.le n hs ha]
    refine ⟨hl,fun hb _ => le_antisymm ?_ hl⟩
    obtain ⟨a,ha,h⟩ := H.eq n hs
    linarith [(he a ha).2 hb,H.le (n+1) hs ha]

end OWMR.Retail
