module

public import Solution.Perturbation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {w : R.Process L} {B : ℝ}

theorem norm_le_terminal (R : Retail) (u w : R.Process L) (n : ℕ) :
    ‖R.clippedState w n - (u n).1.1‖ ≤ R.terminalDistance u w n := by
  have hn : 0 ≤ R.terminalDistance u w n := add_nonneg
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg hn).mpr fun j => ?_)
  · simp only [Prod.fst_sub,Pi.sub_apply,Real.norm_eq_abs]
    exact le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun i => |(R.clippedState w n).1 i - (u n).1.1.1 i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · simp only [Prod.snd_sub,Pi.sub_apply,Real.norm_eq_abs]
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.single_le_sum (f := fun j => |(R.clippedState w n).2 j - (u n).1.1.2 j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

theorem measurable_pathSum (R : Retail) (h : ℝ) (n : ℕ) :
    Measurable (fun w : R.Process L => R.pathSum h w n) :=
  Finset.measurable_fun_sum _ fun k _ => (R.cont_cost h).measurable.comp (measurable_pi_apply k).fst

theorem measurable_terminalBound (R : Retail) (n : ℕ) :
    Measurable (fun z : R.Process L × R.Process L => R.terminalBound z.1 z.2 n) := by
  unfold terminalBound
  fun_prop

theorem sum_integrable_of_change {u v : (ℕ → R.Vec) → R.Process L}
    (hu : Integrable (fun D => R.pathSum h (u D) n) R.stream) (hv : Measurable v)
    (hb : ∀ D, R.InBox D → |R.pathSum h (v D) n - R.pathSum h (u D) n| ≤ B) :
    Integrable (fun D => R.pathSum h (v D) n) R.stream := by
  have hi : Integrable (fun D => R.pathSum h (v D) n - R.pathSum h (u D) n) R.stream :=
    (integrable_const B).mono' ((((R.measurable_pathSum h n).comp hv).aestronglyMeasurable).sub
      hu.aestronglyMeasurable) (R.stream_ae.mono hb)
  simpa only [Pi.sub_def,Pi.add_def,sub_add_cancel] using hi.add hu

namespace Ready
variable (H : R.Ready h C)
include H

theorem walk_norm (hs : s ∈ C.bandSet) :
    ∀ᵐ D ∂R.stream, ∀ k, ‖(C.trajectory s D k).1.1‖ ≤ C.radius :=
  R.stream_ae.mono fun _ hd k => H.prep.norm (H.walk_in hs hd k).1

theorem walk_int (hs : s ∈ C.bandSet) (n : ℕ) :
    Integrable (fun D => R.pathSum h (C.trajectory s D) n) R.stream :=
  (H.walk_run hs).path_int H.prep n (H.walk_norm hs)

theorem walk_value (hs : s ∈ C.bandSet) (n : ℕ) :
    Integrable (fun D => C.V (C.walk s D n)) R.stream :=
  (H.walk_run hs).value_int H.prep ((H.walk_norm hs).mono fun _ hw => hw n)

theorem walk_equal (hs : s ∈ C.bandSet) (n : ℕ) :
    (n:ℝ)*C.c + (∫ _ : ℕ → R.Vec, C.V s ∂R.stream) =
      (∫ D, R.pathSum h (C.trajectory s D) n ∂R.stream) + ∫ D, C.V (C.walk s D n) ∂R.stream :=
  (H.walk_run hs).equal H.prep (Eventually.of_forall fun _ _ => rfl) (H.walk_norm hs) n

theorem terminal_lip (hs : s ∈ C.bandSet) (hd : R.InBox D)
    (hw : R.Reduced (R.clippedState w n)) (ht : R.terminalDistance (C.trajectory s D) w n ≤ 1) :
    ‖R.clippedState w n‖ ≤ C.radius + 1 ∧
    |C.V (R.clippedState w n) - C.V (C.walk s D n)| ≤
      (C.K (C.radius+1) + 1) * R.terminalDistance (C.trajectory s D) w n := by
  have Hs := (H.walk_in hs hd n).1
  have ht' := R.norm_le_terminal (C.trajectory s D) w n
  have hu : ‖R.clippedState w n‖ ≤ C.radius+1 :=
    (norm_le_norm_sub_add _ _).trans ((add_le_add (ht'.trans ht) (H.prep.norm Hs)).trans_eq (add_comm _ _))
  have hp := H.prep.eqn.2.2.2.1 _ (add_nonneg H.prep.radius_pos.le zero_le_one)
  exact ⟨hu,(hp.2.2.2 _ _ hw Hs.1 hu ((H.prep.norm Hs).trans (le_add_of_nonneg_right zero_le_one))).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) ht' (norm_nonneg _) (add_nonneg hp.2.1 zero_le_one))⟩

end Ready
end OWMR.Retail
