module

public import Solution.DirectionalCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

theorem next_nonexp (R : Retail) (x y : R.Pair L) (d : R.Vec) :
    ‖R.nextState x.1 x.2 d - R.nextState y.1 y.2 d‖ ≤ ‖x - y‖ := by
  rw [Prod.norm_def]
  have ha := norm_snd_le (x-y)
  have hb := (norm_snd_le (x-y).1).trans (norm_fst_le (x-y))
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · simp only [Prod.fst_sub,nextState,add_sub_add_right_eq_sub]
    exact (norm_fst_le (x-y).2).trans ha
  · simp only [Prod.snd_sub,Pi.sub_apply,nextState]
    split
    next h =>
      rw [add_sub_add_right_eq_sub]
      exact (norm_le_pi_norm (x-y).1.2 ⟨_,h⟩).trans hb
    next =>
      rw [add_sub_add_right_eq_sub]
      exact (norm_snd_le (x-y).2).trans ha

theorem ships_le_total (R : Retail) (u v : R.Process L) (k : ℕ) (i : Fin R.n) :
    |R.ships (R.differences u v k) i| ≤ R.totalError u v k :=
  Finset.single_le_sum (f := fun j => |R.differences u v k j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i.succ)

def Control.spanBound (C : R.Control L) (J k : ℕ) : ℝ :=
  2 * (((k:ℝ)+1)*C.spacing J) + C.spacing J

namespace GridRun
variable (G : R.GridRun h C J u v)
include G

theorem span_le (k : ℕ) : R.totalError u v k ≤ C.spanBound J k := by
  rw [totalError,G.abs_total]
  exact add_le_add (mul_le_mul_of_nonneg_left (G.linear_growth k) (by norm_num)) (G.err_all _).2

theorem pair_norm (k : ℕ) : ‖(v k).1 - (u k).1‖ ≤ C.spanBound J k := by
  have hp := G.ready.spacing_pos G.size
  have hx (j : ℕ) : C.spacing J ≤ C.spanBound J j := le_add_of_nonneg_left (by positivity)
  have ha (j : ℕ) : ‖(v j).1.2 - (u j).1.2‖ ≤ C.spanBound J j := by
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg (hp.le.trans (hx j))).mpr fun i => ?_) ?_
    · have hn := (R.ships_le_total u v j i).trans (G.span_le j)
      rw [R.diff_at,R.ships_pack] at hn
      exact hn
    · rw [Prod.snd_sub,Real.norm_eq_abs,← R.error_at,abs_of_nonneg (G.err j).1]
      exact (G.err j).2.trans (hx j)
  induction k with
  | zero =>
    rw [Prod.norm_def,Prod.fst_sub,G.start,sub_self,norm_zero]
    exact max_le (hp.le.trans (hx _)) (ha _)
  | succ k ih =>
    rw [Prod.norm_def,Prod.fst_sub,G.left,G.right]
    refine max_le ((R.next_nonexp _ _ _).trans (ih.trans ?_)) (ha _)
    simp only [Control.spanBound,Nat.cast_succ]
    linarith

omit G in
theorem proposal_norm (R : Retail) (u v : R.Process L) (k : ℕ) (l : ℝ) :
    ‖R.proposed l (u k).1 (v k).1 - R.signals (u k).1‖ =
      |l| * ‖R.signals (v k).1 - R.signals (u k).1‖ := by
  have he : R.proposed l (u k).1 (v k).1 =
      R.signals (u k).1 - l • (R.signals (v k).1 - R.signals (u k).1) := rfl
  rw [he,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs]

end GridRun
end OWMR.Retail
