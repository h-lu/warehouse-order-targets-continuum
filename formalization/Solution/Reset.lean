module

public import Solution.Uniform

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β m : ℝ} {s : R.State L} {V : R.State L → ℝ}

def volumeCap (L : ℕ+) : ℝ := (L:ℕ) * R.total

theorem volumeCap_pos (L : ℕ+) : 0 < R.volumeCap L :=
  mul_pos (Nat.cast_pos.mpr L.pos) R.total_pos

def reset (s : R.State L) : R.Action := (R.refill s 0,0)

@[fun_prop] theorem measurable_reset : Measurable (R.reset (L := L)) :=
  (R.measurable_refill.comp (measurable_id.prodMk measurable_const)).prodMk measurable_const

theorem reset_spec (hs : R.Reduced s) (hb : 0 ≤ R.back s) :
    R.Allowed s (R.reset s) ∧ (∑ i, (R.reset s).1 i) = max (R.front s) 0 := by
  have hp := R.topUp_spec hs hs.2
  have hz : R.refill s 0 = R.topUp s 0 := by
    unfold refill
    rw [show (fun i => min ((0:R.Vec) i) (s.1 i)) = 0 from funext fun i => min_eq_left (hs.2 i)]
  have he : (∑ i, R.topUp s 0 i) = max (R.front s) 0 := by
    simpa [max_comm] using hp.2.2
  simp only [reset,hz]
  exact ⟨⟨⟨⟨(le_max_left _ _).trans_eq he.symm,hb⟩,hp.2.1⟩,hp.1⟩,he⟩

def resetSet (s : R.State L) : Prop :=
  R.Reduced s ∧ 0 ≤ R.back s ∧ ∀ i : Fin L, s.2 i ≤ ((L:ℕ) - (i.val:ℝ)) * R.total

theorem reset_zero (L : ℕ+) : R.resetSet (0:R.State L) :=
  ⟨R.zero_reduced _,le_rfl,fun i => mul_nonneg (sub_nonneg.mpr
    (by exact_mod_cast i.isLt.le)) R.total_pos.le⟩

theorem reset_next (hs : R.resetSet s) {D : R.Vec} (hd : D ∈ R.box) :
    R.resetSet (R.nextState s (R.reset s) D) := by
  refine ⟨R.next_reduced hs.1 (R.reset_spec hs.1 hs.2.1).1 hd,?_,fun i => ?_⟩
  · rw [R.next_back]
    exact add_nonneg le_rfl (R.sum_nonneg hd.1)
  · simp only [nextState]
    by_cases hi : i.val + 1 < (L:ℕ)
    · rw [dite_eq_left hi]
      have h := hs.2.2 ⟨i.val+1,hi⟩
      simp only [Nat.cast_add,Nat.cast_one] at h
      linarith [R.sum_le_total hd]
    · have he : (L:ℕ) = i.val+1 := by omega
      have hf : ((L:ℕ):ℝ) - (i.val:ℝ) = 1 := by rw [show ((L:ℕ):ℝ) = (i.val:ℝ) + 1 by exact_mod_cast he]; ring
      rw [dite_eq_right hi,hf,one_mul]
      simpa [reset] using R.sum_le_total hd

def trialGain (L : ℕ+) : ℝ := R.costCeiling (R.volumeCap L) + 1

theorem trial_pos (L : ℕ+) : 0 < R.trialGain L :=
  add_pos_of_nonneg_of_pos (R.ceiling_nonneg (R.volumeCap_pos L).le) one_pos

theorem reset_cost (hh : h ∈ R.rates) (hs : R.Reduced s) (hb : 0 ≤ R.back s)
    (hf : R.front s ≤ R.volumeCap L) : R.cost h s (R.reset s) ≤ R.trialGain L := by
  obtain ⟨ha,he⟩ := R.reset_spec hs hb
  have hh' := hb.trans (R.back_le_front hs.1)
  rw [max_eq_left hh'] at he
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  exact R.allocation_ceiling hh ha.2 (fun i => (R.coord_le_sum ha.2 i).trans (he.le.trans hf))
    ((abs_of_nonneg hh').le.trans hf)

theorem trial_iter (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.resetSet s) (n : ℕ) :
    R.iter h β n s ≤ R.trialGain L / (1-β) := by
  have hp := sub_pos.mpr hβ.2
  induction n generalizing s with
  | zero => exact (div_pos (R.trial_pos L) hp).le
  | succ n ih =>
    have h := (R.reset_spec hs.1 hs.2.1).1
    refine ((R.iter_stage hh hβ.1 n).le _ hs.1 _ h).trans ?_
    have hf : R.front s ≤ R.volumeCap L := by
      simpa [volumeCap,front] using hs.2.2 ⟨0,L.pos⟩
    refine le_trans (add_le_add (R.reset_cost hh hs.1 hs.2.1 hf)
      (mul_le_mul_of_nonneg_left (mean_le (R.next_integrable (R.iter_cont _ _ _) hs.1 h)
        (R.day_ae.mono fun _ hd => ih (R.reset_next hs hd))) hβ.1)) ?_
    exact le_of_eq (by field_simp; ring)

theorem trial_bound (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (H : R.DiscountFacts h β m V) :
    (1-β)*m ≤ R.trialGain L := by
  rw [mul_comm,← le_div_iff₀ (sub_pos.mpr hβ.2)]
  refine (H.lower (R.zero_reduced L)).trans ?_
  rw [H.unique hh hβ (R.zero_reduced L)]
  exact ciSup_le (R.trial_iter hh hβ (R.reset_zero L))

end OWMR.Retail
