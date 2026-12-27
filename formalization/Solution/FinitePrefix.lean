module

public import Solution.WaitingRec

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a : R.Action} {v : R.Vec}
    {h p : ℝ}

theorem Allowed.change_p {R : Retail} {s : R.State L} {a : R.Action}
    (H : R.Allowed s a) (hp : p ≤ R.back s) : R.Allowed s (a.1,p) :=
  ⟨⟨⟨H.1.1.1,hp⟩,H.1.2⟩,H.2⟩

namespace FiniteValues

variable {R} {F : ℕ → R.State L → ℝ} {n : ℕ}

theorem zero (H : R.FiniteValues h 1 F) (hs : R.Reduced s) : F 0 s = 0 :=
  ((H 0).2 _ hs).2.1

theorem le (H : R.FiniteValues h 1 F) (n : ℕ) (hs : R.Reduced s) (ha : R.Allowed s a) :
    F (n+1) s ≤ R.objective h (F n) s a := by
  rw [R.objective_dp]
  exact ((H n).2 s hs).2.2.2.2.1 a ha

theorem eq (H : R.FiniteValues h 1 F) (n : ℕ) (hs : R.Reduced s) :
    ∃ a, R.Allowed s a ∧ F (n+1) s = R.objective h (F n) s a := by
  obtain ⟨a,ha,he⟩ := ((H n).2 s hs).2.2.2.2.2
  exact ⟨a,ha.1,he.trans (R.objective_dp _ _ _ _).symm⟩

theorem int (H : R.FiniteValues h 1 F) (n : ℕ) (hs : R.Reduced s) (ha : R.Allowed s a) :
    Integrable (fun D => F n (R.nextState s a D)) R.day :=
  R.next_integrable (H n).1 hs ha

theorem objective_zero (H : R.FiniteValues h 1 F) (hs : R.Reduced s) (ha : R.Allowed s a) :
    R.objective h (F 0) s a = R.cost h s a := by
  rw [objective,integral_eq_zero_of_ae (R.day_ae.mono fun _ hD =>
    H.zero (R.next_reduced hs ha hD)),add_zero]

/-- All decisions whose arrivals are beyond the last stage can be replaced,
including at the first date. -/
theorem prefix_le (H : R.FiniteValues h 1 F) (hn : n ≤ (L:ℕ))
    (hs : R.Reduced s) (ht : R.Reduced t) (hr : s.1 = t.1)
    (hb : ∀ j : Fin L, j.val < n → s.2 j = t.2 j) : F n t ≤ F n s := by
  induction n generalizing s t with
  | zero => rw [H.zero hs,H.zero ht]
  | succ n ih =>
    have hf : R.front s = R.front t := hb _ (Nat.succ_pos _)
    obtain ⟨a,ha,he⟩ := H.eq n hs
    let b : R.Action := (a.1,R.back t)
    have h' : R.Allowed t b := ⟨⟨⟨hf.ge.trans ha.1.1.1,le_rfl⟩,ha.1.2.trans_eq hr⟩,ha.2⟩
    rw [he,objective]
    refine (H.le n ht h').trans (add_le_add (by simp [cost,hf,b]) ?_)
    refine integral_mono_ae (H.int n ht h') (H.int n hs ha) ?_
    filter_upwards [R.day_ae] with D hd
    refine ih (by omega) (R.next_reduced hs ha hd) (R.next_reduced ht h' hd) rfl ?_
    intro j hj
    have hi : j.val+1 < (L:ℕ) := by omega
    simp only [nextState,dite_eq_left hi,hb ⟨_,hi⟩ (by simp; omega)]

theorem replace_p (H : R.FiniteValues h 1 F) (hn : n < (L:ℕ))
    (hs : R.Reduced s) (ha : R.Allowed s a) (hp : p ≤ R.back s) :
    R.objective h (F n) s (a.1,p) = R.objective h (F n) s a := by
  apply congrArg (R.cost h s a + ·)
  apply integral_congr_ae
  filter_upwards [R.day_ae] with D hd
  have hb (j : Fin L) (hj : j.val < n) :
      (R.nextState s a D).2 j = (R.nextState s (a.1,p) D).2 j := by
    simp only [nextState,dite_eq_left (show j.val+1 < (L:ℕ) by omega)]
  have h₁ := R.next_reduced hs ha hd
  have h₂ := R.next_reduced hs (ha.change_p hp) hd
  exact le_antisymm (H.prefix_le hn.le h₁ h₂ rfl hb)
    (H.prefix_le hn.le h₂ h₁ rfl fun j hj => (hb j hj).symm)

theorem choose_p (H : R.FiniteValues h 1 F) (hn : n < (L:ℕ)) (hs : R.Reduced s)
    (hp : p ≤ R.back s) :
    ∃ a, R.Allowed s a ∧ a.2 = p ∧ F (n+1) s = R.objective h (F n) s a := by
  obtain ⟨a,ha,he⟩ := H.eq n hs
  exact ⟨(a.1,p),ha.change_p hp,rfl,he.trans (H.replace_p hn hs ha hp).symm⟩

end FiniteValues
end OWMR.Retail
