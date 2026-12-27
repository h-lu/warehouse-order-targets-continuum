module

public import Solution.Value

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {D : R.Vec}
    {P B T : ℝ} {M : ℝ → ℝ}

theorem LA_pos (L : ℕ+) : 0 < R.LA L := R.volumeCap_pos L

/-- A common upper profile used both on the large box and in the thin band. -/
def Profile (T : ℝ) (s : R.State L) : Prop :=
  ∀ j, s.2 j ≤ T - (j.val : ℝ) * R.total

theorem Profile.front {R : Retail} {s : R.State L} (H : R.Profile T s) : R.front s ≤ T := by
  simpa only [Retail.front,Nat.cast_zero,zero_mul,sub_zero] using H ⟨0,L.pos⟩

theorem profile_iff :
    R.Profile (P + R.LA L) s ↔
      ∀ j, s.2 j ≤ P + (((L:ℕ):ℝ) - j.val) * R.total := by
  simp only [Profile,LA,sub_mul,add_sub_assoc]

theorem shift_cap (hs : R.Profile T s) (hp : a.2 ≤ T - R.LA L)
    (D : R.Vec) (j : Fin L) :
    (R.nextState s a D).2 j ≤ T - ((j.val : ℝ) + 1) * R.total + ∑ i, D i := by
  apply add_le_add_left
  by_cases hi : j.val + 1 < (L:ℕ)
  · rw [dite_eq_left hi]
    simpa only [Nat.cast_add,Nat.cast_one] using hs ⟨j.val+1,hi⟩
  · rw [dite_eq_right hi,show (j.val : ℝ)+1 = ((L:ℕ):ℝ) by exact_mod_cast
      (show j.val + 1 = (L:ℕ) by omega)]
    exact hp

theorem profile_next (hs : R.Profile T s) (hp : a.2 ≤ T - R.LA L) (hd : D ∈ R.box) :
    R.Profile T (R.nextState s a D) := by
  intro j
  linarith [R.shift_cap hs hp D j,R.sum_le_total hd]

theorem profile_later {x : ℕ → R.Pair L} {D : ℕ → R.Vec}
    (hD : ∀ t, D t ∈ R.box)
    (hs : ∀ t, (x (t+1)).1 = R.nextState (x t).1 (x t).2 (D t))
    (hp : ∀ t, (x t).2.2 ≤ T - R.LA L) {t : ℕ} (ht : (L:ℕ) ≤ t) :
    R.Profile T (x t).1 := by
  intro j
  let n := (L:ℕ) - j.val
  have hn : j.val + n = (L:ℕ) := by unfold n; omega
  obtain ⟨k,hk⟩ : ∃ k, t = k+n := ⟨t-n,by omega⟩
  rw [hk,R.coord_shift hs _ _ _ hn.le,dite_eq_right (not_lt.mpr hn.ge)]
  have hX : (∑ l ∈ Finset.range n, ∑ i, D (k+l) i) ≤ (n:ℝ)*R.total := by
    simpa using (Finset.sum_le_sum (s := Finset.range n)
      (fun l _ => R.sum_le_total (hD (k+l))))
  have he : ((L:ℕ):ℝ) = j.val + (n:ℝ) := by exact_mod_cast hn.symm
  have h := hp k
  unfold LA at h
  rw [he] at h
  linarith

theorem LargeBox.radius {R : Retail} (H : R.LargeBox L P M B) :
    P + R.LA L + R.total < B :=
  lt_of_le_of_lt (add_le_add_left (le_max_right _ _) _) H

theorem LargeBox.split {R : Retail} (H : R.LargeBox L P M B) :
    M (P + R.LA L) + R.total < B :=
  lt_of_le_of_lt (add_le_add_left (le_max_left _ _) _) H

theorem pipe_norm (hP : 0 < P) (hs : R.Reduced s) (hb : -R.LA L ≤ R.back s)
    (hc : R.Profile (P + R.LA L) s) : ‖s.2‖ ≤ P + R.LA L :=
  (pi_norm_le_iff_of_nonneg (add_pos hP (R.LA_pos L)).le).mpr fun j =>
    abs_le.mpr ⟨(neg_le_neg (le_add_of_nonneg_left hP.le)).trans (hb.trans
      (R.back_le_at hs.1 j)),(R.front_le_at hs.1 j).trans hc.front⟩

end OWMR.Retail
