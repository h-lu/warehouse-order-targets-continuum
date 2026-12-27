module

public import Solution.Defer

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {h β : ℝ}

theorem iter_step (hh : h ∈ R.rates) (hβ : 0 ≤ β) (n : ℕ) :
    (∀ (s t : R.State L) k d, R.Raised s t k d → R.iter h β n t ≤ R.iter h β n s) ∧
    R.Stage (L := L) h β (R.iter h β (n+1)) (R.iter h β n) := by
  have aux (n : ℕ) (hprev : ∀ (s t : R.State L) k d, R.Raised s t k d →
      R.iter h β n t ≤ R.iter h β n s) :
      R.Stage (L := L) h β (R.iter h β (n+1)) (R.iter h β n) := by
    have hi := fun s (hs : R.Reduced (L := L) s) a ha =>
      R.next_integrable (R.iter_cont h β n) hs (a := a) ha
    refine ⟨hi,fun s hs a ha => ?_,fun s hs => ?_⟩
    · by_cases hp : R.floorP s ≤ a.2
      · exact (R.iter_spec h β n hs).1 a ⟨ha,hp⟩
      have hc : R.CompactChoice s (a.1,R.floorP s) :=
        ⟨⟨⟨⟨ha.1.1.1,min_le_left _ _⟩,ha.1.2⟩,ha.2⟩,le_rfl⟩
      refine ((R.iter_spec h β n hs).1 _ hc).trans ?_
      simpa only [mul_zero,add_zero] using R.dp_defer hs ha (lt_of_not_ge hp) hi hβ h
        (m := 0) (fun u v hr => by rw [add_zero]; exact hprev u v _ _ hr)
    · obtain ⟨a,ha,he⟩ := (R.iter_spec h β n hs).2
      exact ⟨a,ha.1,he⟩
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ => le_rfl,aux _ (fun _ _ _ _ _ => le_rfl)⟩
  | succ n ih =>
    suffices h' : ∀ (s t : R.State L) k d, R.Raised s t k d →
        R.iter h β (n+1) t ≤ R.iter h β (n+1) s from ⟨h',aux _ h'⟩
    intro s t k d hr
    cases k with
    | zero =>
      exact (le_add_of_nonneg_right (mul_nonneg hh.1.le hr.pos)).trans (ih.2.first hr)
    | succ k =>
      simpa using ih.2.later hβ hr (m := 0) (fun u v hu => by
        rw [add_zero]; exact ih.1 u v _ _ hu)

theorem iter_stage (hh : h ∈ R.rates) (hβ : 0 ≤ β) (n : ℕ) :
    R.Stage (L := L) h β (R.iter h β (n+1)) (R.iter h β n) :=
  (R.iter_step hh hβ n).2

theorem iter_nonneg (hh : h ∈ R.rates) (hβ : 0 ≤ β) (n : ℕ) (hs : R.Reduced s) :
    0 ≤ R.iter h β n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := (R.iter_spec h β n hs).2
    rw [he]
    exact add_nonneg (R.cost_nonneg hh ha.1.1.1) (mul_nonneg hβ (integral_nonneg_of_ae
      (R.day_ae.mono fun _ hD => ih (R.next_reduced hs ha.1 hD))))

theorem iter_mono (hh : h ∈ R.rates) (hβ : 0 ≤ β) (hs : R.Reduced s) :
    Monotone (fun n => R.iter h β n s) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing s with
  | zero => exact R.iter_nonneg hh hβ 1 hs
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := (R.iter_spec h β (n+1) hs).2
    refine ((R.iter_spec h β n hs).1 _ ha).trans (le_trans ?_ he.ge)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (integral_mono_ae
      (R.next_integrable (R.iter_cont h β n) hs ha.1)
      (R.next_integrable (R.iter_cont h β (n+1)) hs ha.1)
      (R.day_ae.mono fun _ hD => ih (R.next_reduced hs ha.1 hD))) hβ) _

theorem Stage.more_caps {R : Retail} {U V : R.State L → ℝ}
    (H : R.Stage h β U V) {s t} (hs : R.Reduced s) (ht : R.Reduced t)
    (hb : s.2 = t.2) (hr : s.1 ≤ t.1) : U t ≤ U s := by
  obtain ⟨a,ha,he⟩ := H.eq _ hs
  have ha' : R.Allowed t a := ⟨⟨by simpa only [Free,front,back,hb] using ha.1.1,
    ha.1.2.trans hr⟩,ha.2⟩
  rw [he]
  refine (H.le _ ht _ ha').trans_eq ?_
  simp only [dp,cost,front,nextState,hb]

end OWMR.Retail
