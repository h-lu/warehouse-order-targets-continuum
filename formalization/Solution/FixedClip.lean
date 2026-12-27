module

public import Solution.FixedDiscount

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a : ℝ} {D : R.Vec} {v : R.Vec}

def shortState (s : R.State L) : R.State L := (fun i => min (s.1 i) (R.LA L),s.2)

theorem short_fixed (hs : s ∈ R.fixedSet L a) : R.shortState s ∈ R.fixedSet L a := by
  have ha := R.trim_allowed (R.LA_pos L).le (R.fixed_iff.mp hs).2.2
    (R.keep_allowed hs.1) rfl (fun _ => min_le_left _ _)
  exact ⟨⟨⟨ha.1.1.1,hs.1.1.2⟩,ha.2⟩,hs.2⟩

theorem short_norm (ha : -R.LA L < a) (hs : s ∈ R.fixedSet L a) :
    ‖R.shortState s‖ ≤ R.LA L := by
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg (R.LA_pos L).le).mpr fun i =>
    (abs_of_nonneg ((R.short_fixed hs).1.2 i)).le.trans (min_le_right _ _)) (R.fixed_pipe ha (R.short_fixed hs))

theorem short_distance (s t : R.State L) : ‖R.shortState s - R.shortState t‖ ≤ ‖s-t‖ := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_) (norm_snd_le (s-t))
  have he : |s.1 i - t.1 i| ≤ ‖s-t‖ :=
    (norm_le_pi_norm ((s-t).1) i).trans (norm_fst_le _)
  change |min (s.1 i) (R.LA L) - min (t.1 i) (R.LA L)| ≤ _
  grind

theorem fixed_act_norm (ha : a ∈ Ioo (-R.LA L) 0) (hv : 0 ≤ v) (hc : ∀ i, v i ≤ R.LA L) :
    ‖(v,a)‖ ≤ R.LA L := by
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg (R.LA_pos L).le).mpr fun i =>
    (abs_of_nonneg (hv i)).le.trans (hc i))
    (abs_le.mpr ⟨ha.1.le,ha.2.le.trans (R.LA_pos L).le⟩)

theorem fixed_next_norm (ha : a ∈ Ioo (-R.LA L) 0) (hs : s ∈ R.fixedSet L a)
    (hv : R.Allowed s (v,a)) (hc : ∀ i, v i ≤ R.LA L) (hd : D ∈ R.box) :
    ‖R.nextState s (v,a) D‖ ≤ R.LA L + R.total :=
  R.norm_next (R.fixed_pipe ha.1 hs) (R.fixed_act_norm ha hv.2 hc) hd

theorem FixedParams.short {R : Retail} {s : R.State L} {h β}
    (H : R.FixedParams L h a β) (hs : s ∈ R.fixedSet L a) :
    R.fixedPV h a β (R.shortState s) = R.fixedPV h a β s :=
  le_antisymm (H.trim hs (R.short_fixed hs) rfl (fun _ => le_rfl))
    (H.trim (R.short_fixed hs) hs rfl (fun _ =>
      (min_le_left _ _).trans (min_le_left _ _)))

theorem FixedParams.path_norm {R : Retail} {s : R.State L} {h β} {z : Seed}
    {π : R.Plan L z} {ω : z.Ω × (ℕ → R.Vec)}
    (H : R.FixedParams L h a β) (hs : ‖s‖ ≤ R.LA L)
    (hp : ∀ j, (R.path s π ω j).1 ∈ R.fixedSet L a ∧
      R.FixedChoice a (R.path s π ω j).1 (R.path s π ω j).2)
    (hc : ∀ j i, (R.path s π ω j).2.1 i ≤ R.LA L)
    (hd : ∀ j, ω.2 j ∈ R.box) (n : ℕ) : ‖R.path s π ω n‖ ≤ R.LA L + R.total := by
  have hb (n) : (R.path s π ω n).2 = ((R.path s π ω n).2.1,a) := Prod.ext rfl (hp n).2.2
  have ha (n) := (hp n).2.1
  rw [Prod.norm_def]
  refine max_le ?_ ((congrArg norm (hb n)).le.trans ((R.fixed_act_norm H.coord
    (ha n).2 (hc n)).trans (le_add_of_nonneg_right R.total_pos.le)))
  cases n with
  | zero => exact hs.trans (le_add_of_nonneg_right R.total_pos.le)
  | succ n =>
    rw [R.path_step,hb n]
    exact R.fixed_next_norm H.coord (hp n).1 ((ha n).change_p (hp n).1.2.1) (hc n) (hd n)

end OWMR.Retail
