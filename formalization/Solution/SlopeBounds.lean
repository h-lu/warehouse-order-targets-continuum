module

public import Solution.Constrained

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B v w : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

namespace CapProblem
variable (H : R.CapProblem h r e c V t l) (hz : ζ ∈ R.generated L (R.edge L + e))
include H hz

theorem open_exact (P : R.OpenSplit h (R.edge L + e) V ζ b v)
    (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V ζ) b)
    (hp : 0 < deriv (R.fixedM h (R.edge L + e) V ζ) b) :
    (∑ i, v i) = b := by
  by_contra h
  have hl := P.total.lt_of_ne (Ne.symm h)
  have hu := (H.offset.M_convex H.details hz).deriv_le_slope (mem_univ _) (mem_univ _) hl hd
  rw [slope_def_field] at hu
  obtain ⟨w,Q⟩ := H.offset.open_exists H.details hz (∑ i, v i)
  exact (hp.trans_le hu).not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Q.eq.ge.trans ((Q.least v P.nonneg le_rfl).trans P.eq.le))) (sub_nonneg.mpr hl.le))

theorem increase_cost (P : R.OpenSplit h (R.edge L + e) V ζ b v)
    (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V ζ) b)
    (i : Fin R.n) {x : ℝ} (hx : v i < x) :
    deriv (R.fixedM h (R.edge L + e) V ζ) b ≤
      (R.piece h (R.edge L + e) e V ζ i x - R.piece h (R.edge L + e) e V ζ i (v i))/(x-v i) := by
  have hp := sub_pos.mpr hx
  have hn := (P.nonneg i).trans hx.le
  obtain ⟨w,Q⟩ := H.offset.open_exists H.details hz (b + (x-v i))
  have hf := Q.least _ (R.update_nonneg P.nonneg i hn)
    (by rw [R.total_update]; exact add_le_add_left P.total _)
  have hu := (H.offset.M_convex H.details hz).deriv_le_slope (mem_univ _) (mem_univ _)
    (lt_add_of_pos_right b hp) hd
  rw [slope_def_field,add_sub_cancel_left,← Q.eq,← P.eq] at hu
  rw [← H.details.update h hz P.nonneg i hn]
  exact hu.trans (div_le_div_of_nonneg_right (sub_le_sub hf le_rfl) hp.le)

theorem decrease_cost (Q : R.BoxSplit h (R.edge L + e) V ζ B b w)
    (hB : b < ∑ i, B i) (i : Fin R.n) {x : ℝ} (hx : 0 ≤ x) (hl : x < w i) :
    (R.piece h (R.edge L + e) e V ζ i (w i) - R.piece h (R.edge L + e) e V ζ i x)/(w i-x) ≤
      derivWithin (R.fixedW h (R.edge L + e) V ζ B) (Iio b) b := by
  have hn := Q.mem.1.trans Q.mem.2
  have hp := sub_lt_self b (sub_pos.mpr hl)
  obtain ⟨y,Y⟩ := H.box_exists hz hn (hp.trans hB).le
  have ht : Function.update w i x ≤ B := by
    intro j
    rcases eq_or_ne j i with rfl|h
    · rw [Function.update_self]; exact hl.le.trans (Q.mem.2 _)
    · rw [Function.update_of_ne h]; exact Q.mem.2 j
  have hy := Y.least _ ⟨R.update_nonneg Q.mem.1 i hx,ht⟩
    (by rw [R.total_update]; linarith [Q.total])
  have hu := H.W_slope hz hn hp hB
  rw [Q.eq,Y.eq,sub_sub_cancel] at hu
  refine le_trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hl.le)) hu
  linarith [H.details.update h hz Q.mem.1 i hx]

end CapProblem
end OWMR.Retail
