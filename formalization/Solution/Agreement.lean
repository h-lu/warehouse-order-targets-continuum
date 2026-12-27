module

public import Solution.Adjusted

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {x y : ℕ → R.Pair L}

theorem Adjusted.agree (H : R.Adjusted D x y) {K B : ℝ}
    (hb : ‖(y 0).1‖ ≤ B) (hx : ∀ j, ‖x j‖ ≤ K)
    {T : ℕ} (hc : ∀ i, K+B ≤ R.cumulative D T i) :
    ∀ j ≥ T+(L:ℕ)+1, x j = y j := by
  have hf (j : ℕ) (hj : T ≤ j) (i) : K+B ≤ R.cumulative D j i :=
    (hc i).trans (R.cum_mono H.box hj i)
  have hr (j : ℕ) (hj : T ≤ j) : (x j).1.1 ≤ (y j).1.1 := by
    intro i
    have hle : (x j).1.1 i ≤ K := (le_abs_self _).trans ((norm_le_pi_norm _ _).trans
      ((norm_fst_le _).trans ((norm_fst_le _).trans (hx j))))
    have hB := (norm_nonneg _).trans hb
    exact (le_min le_rfl (by linarith [hf j hj i])).trans (H.retail j i)
  have hp (j : ℕ) (hj : T ≤ j) : (y j).2.2 = (x j).2.2 := by
    have hl := (abs_le.mp ((R.back_norm (y 0).1).trans ((norm_snd_le _).trans hb))).1
    have hle := ((le_abs_self _).trans (R.back_norm (x j).1)).trans
      ((norm_snd_le _).trans ((norm_fst_le _).trans (hx j)))
    obtain ⟨i⟩ := R.index_exists
    have hu := (hf j hj i).trans (R.coord_le_sum (R.cum_nonneg H.box j) i)
    rw [H.rule]
    exact min_eq_left ((H.source j).1.1.2.trans
      ((le_min le_rfl (by linarith)).trans (H.last j)))
  have hw (j : ℕ) (hj : T+(L:ℕ) ≤ j) : (x j).1.2 = (y j).1.2 := by
    ext i
    let n := (L:ℕ) - i.val
    have hi : i.val + n = (L:ℕ) := by unfold n; omega
    have hn : T ≤ j - n := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
    have h' : T ≤ k := by omega
    rw [hk,Nat.add_comm n k,R.coord_shift H.first _ _ _ hi.le,
      R.coord_shift H.second _ _ _ hi.le,dite_eq_right (not_lt.mpr hi.ge),
      dite_eq_right (not_lt.mpr hi.ge),hp k h']
  have ha (j : ℕ) (hj : T+(L:ℕ) ≤ j) : (y j).2 = (x j).2 := by
    have h := H.source j
    rw [H.rule]
    exact R.adjusted_free ⟨⟨by simpa only [Free,front,back,hw j hj] using h.1.1,
      h.1.2.trans (hr j (by omega))⟩,h.2⟩
  rintro (_|j) hj
  · omega
  · refine Prod.ext (Prod.ext ?_ (hw _ (by omega))) (ha _ (by omega)).symm
    rw [H.first,H.second,ha j (by omega)]
    rfl

end OWMR.Retail
