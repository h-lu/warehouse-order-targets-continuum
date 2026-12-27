module

public import Solution.FixedComparison

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a h β : ℝ}

def fixedIter (h a β : ℝ) : ℕ → R.State L → ℝ
  | 0 => 0
  | n+1 => R.fixedOp h a β (fixedIter h a β n)

theorem fixed_cont (h β : ℝ) (ha : a ≤ 0) (n : ℕ) :
    ContinuousOn (R.fixedIter (L := L) h a β n) (R.fixedSet L a) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact (R.continuous_minAt (R.cont_forced h β ha ih)).mono (fun _ hs => hs.1)

theorem fixed_iter_step (h β : ℝ) (ha : a ∈ Ioo (-R.LA L) 0) (n : ℕ) :
    R.FStep (L := L) h a β (R.fixedIter h a β (n+1)) (R.fixedIter h a β n) :=
  R.fixed_stage _ _ ha (R.fixed_cont _ _ ha.2.le n)

theorem fixed_iter_convex (h : ℝ) (ha : a ∈ Ioo (-R.LA L) 0) (hβ : 0 ≤ β) (n : ℕ) :
    ConvexOn ℝ (R.fixedSet L a) (R.fixedIter h a β n) := by
  induction n with
  | zero => exact convexOn_const _ (R.fixed_convex a L)
  | succ n ih => exact (R.fixed_iter_step _ _ ha n).convex ha.2.le hβ ih

theorem fixed_trim (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0) (hβ : 0 ≤ β) (n : ℕ)
    (hs : s ∈ R.fixedSet L a) (ht : t ∈ R.fixedSet L a)
    (he : t.2 = s.2) (hr : ∀ i, min (s.1 i) (R.LA L) ≤ t.1 i) :
    R.fixedIter h a β n t ≤ R.fixedIter h a β n s := by
  induction n generalizing s t with
  | zero => exact le_rfl
  | succ n ih => exact ((R.fixed_iter_step h β ha n).trim ha.2.le hh hβ (fun _ hs _ => ih hs) hs ht he hr).1

theorem fixed_iter_nonneg (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0)
    (hβ : 0 ≤ β) (n : ℕ) (hs : s ∈ R.fixedSet L a) :
    0 ≤ R.fixedIter h a β n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := (R.fixed_iter_step h β ha n).eq s hs
    rw [he]
    exact add_nonneg (R.cost_nonneg hh hv.1.1) (mul_nonneg hβ (integral_nonneg_of_ae
      (R.day_ae.mono fun _ hd => ih (R.fixed_next ha.2.le hs hv hd))))

theorem fixed_iter_mono (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0)
    (hβ : 0 ≤ β) (hs : s ∈ R.fixedSet L a) :
    Monotone (fun n => R.fixedIter h a β n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero => exact R.fixed_iter_nonneg hh ha hβ 1 hs
  | succ n ih =>
    exact (R.fixed_iter_step h β ha n).mono (R.fixed_iter_step _ _ ha (n+1)) ha.2.le hβ
      (fun _ => ih) hs

theorem fixed_trial (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0)
    (hs : s ∈ R.fixedSet L a) :
    ∃ v, R.Allowed s (v,a) ∧ R.cost h s (v,a) ≤ R.trialGain L := by
  have hu := R.trim_allowed (R.LA_pos L).le (R.fixed_iff.mp hs).2.2
    ((R.keep_allowed hs.1).change_p hs.2.1) rfl (fun _ => min_le_left _ _)
  exact ⟨_,hu,(R.allocation_ceiling hh hu.2 (fun _ => min_le_right _ _)
    ((R.front_norm _).trans (R.fixed_pipe ha.1 hs))).trans (le_add_of_nonneg_right zero_le_one)⟩

theorem fixed_iter_bound (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0)
    (hβ : β ∈ Ico 0 1) (n : ℕ) (hs : s ∈ R.fixedSet L a) :
    R.fixedIter h a β n s ≤ R.trialGain L / (1-β) := by
  let M := R.trialGain L / (1-β)
  induction n generalizing s with
  | zero => exact (div_pos (R.trial_pos _) (sub_pos.mpr hβ.2)).le
  | succ n ih =>
    obtain ⟨v,hv,hc⟩ := R.fixed_trial hh ha hs
    have hi := R.fixed_integrable ha.2.le (R.fixed_cont h β ha.2.le n) hs hv
    have hle := integral_mono_ae hi (integrable_const M)
      (R.day_ae.mono fun _ hd => ih (R.fixed_next ha.2.le hs hv hd))
    rw [integral_const,probReal_univ,one_smul] at hle
    refine ((R.fixed_iter_step h β ha n).le _ hs _ hv).trans
      ((add_le_add hc (mul_le_mul_of_nonneg_left hle hβ.1)).trans_eq ?_)
    unfold M
    linarith [div_mul_cancel₀ (R.trialGain L) (sub_pos.mpr hβ.2).ne']

end OWMR.Retail
