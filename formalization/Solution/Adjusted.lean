module

public import Solution.CostDistance

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {D : ℕ → R.Vec} {x y : ℕ → R.Pair L}

structure Adjusted (D : ℕ → R.Vec) (x y : ℕ → R.Pair L) : Prop where
  box : ∀ t, D t ∈ R.box
  source : ∀ j, R.Allowed (x j).1 (x j).2
  init : R.Reduced (y 0).1
  first : ∀ j, (x (j+1)).1 = R.nextState (x j).1 (x j).2 (D j)
  second : ∀ j, (y (j+1)).1 = R.nextState (y j).1 (y j).2 (D j)
  rule : ∀ j, (y j).2 = R.adjust (y j).1 (x j).2

namespace Adjusted
variable {R} {δ : ℝ}

theorem feasible (H : R.Adjusted D x y) (j : ℕ) :
    R.Reduced (y j).1 ∧ R.Allowed (y j).1 (y j).2 := by
  suffices hs : R.Reduced (y j).1 by
    rw [H.rule]
    exact ⟨hs,(R.adjust_spec hs (a := (x j).2) (H.source j).2).1⟩
  induction j with
  | zero => exact H.init
  | succ j ih =>
    rw [H.second,H.rule]
    exact R.next_reduced ih (R.adjust_spec ih (a := (x j).2) (H.source j).2).1 (H.box _)

theorem lower (H : R.Adjusted D x y) (j : ℕ) (i : Fin R.n) :
    min ((x j).2.1 i) ((y j).1.1 i) ≤ (y j).2.1 i := by
  rw [H.rule]
  exact (R.adjust_spec (H.feasible j).1 (a := (x j).2) (H.source j).2).2.1 i

theorem retail (H : R.Adjusted D x y) (j : ℕ) (i : Fin R.n) :
    min ((x j).1.1 i) (R.cumulative D j i) ≤ (y j).1.1 i := by
  induction j with
  | zero =>
    rw [R.cum_zero]
    exact (min_le_right _ _).trans (H.init.2 i)
  | succ j ih =>
    rw [H.first,H.second,R.cum_step]
    simp only [nextState,Pi.add_apply,min_add_add_right]
    exact add_le_add_left ((le_min (min_le_left _ _) ((le_min
      ((min_le_left _ _).trans ((H.source j).1.2 i)) (min_le_right _ _)).trans ih)).trans
        (H.lower j i)) _

theorem last (H : R.Adjusted D x y) (j : ℕ) :
    min (R.back (x j).1) (R.back (y 0).1 + ∑ i, R.cumulative D j i) ≤ R.back (y j).1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [H.first,H.second,R.next_back,R.next_back,H.rule,R.cum_step]
    simp only [adjust,Pi.add_apply,Finset.sum_add_distrib,← add_assoc,min_add_add_right]
    exact add_le_add_left (le_min (min_le_left _ _) ((le_min
      ((min_le_left _ _).trans (H.source j).1.1.2) (min_le_right _ _)).trans ih)) _

theorem distance (H : R.Adjusted D x y) (hδ : ‖(x 0).1 - (y 0).1‖ ≤ δ) (j : ℕ) :
    (∀ i, (x j).1.1 i - (y j).1.1 i ≤ δ) ∧
    ∀ i, |(x j).1.2 i - (y j).1.2 i| ≤ δ := by
  have hd := (norm_nonneg _).trans hδ
  induction j with
  | zero =>
    exact ⟨fun i => (le_abs_self _).trans ((norm_le_pi_norm ((x 0).1-(y 0).1).1 i).trans
      ((norm_fst_le _).trans hδ)),fun i => (norm_le_pi_norm ((x 0).1-(y 0).1).2 i).trans
        ((norm_snd_le _).trans hδ)⟩
  | succ j ih =>
    constructor
    · intro i
      rw [H.first,H.second]
      simp only [nextState,Pi.add_apply,add_sub_add_right_eq_sub]
      rw [sub_le_iff_le_add,← sub_le_iff_le_add']
      exact le_trans (le_min (by linarith) (by linarith [(H.source j).1.2 i,ih.1 i])) (H.lower j i)
    · intro i
      rw [H.first,H.second]
      simp only [nextState,add_sub_add_right_eq_sub]
      split
      · exact ih.2 _
      · have hh : |R.back (x j).1 - R.back (y j).1| ≤ δ := ih.2 _
        rw [H.rule]
        simp only [adjust]
        rcases le_total (x j).2.2 (R.back (y j).1) with hp|hp
        · simpa [min_eq_left hp] using hd
        rw [min_eq_right hp,abs_of_nonneg (sub_nonneg.mpr hp)]
        exact (sub_le_sub (H.source j).1.1.2 le_rfl).trans (abs_sub_le_iff.mp hh).1

theorem cost (H : R.Adjusted D x y) {h : ℝ} (hh : h ∈ R.rates)
    (hδ : ‖(x 0).1 - (y 0).1‖ ≤ δ) (j : ℕ) :
    |R.cost h (x j).1 (x j).2 - R.cost h (y j).1 (y j).2| ≤
      R.slope R.Hmin * (1 + (R.n:ℝ)) * δ := by
  have h0 := (norm_nonneg _).trans hδ
  have hd := H.distance hδ j
  have hf : |R.front (x j).1 - R.front (y j).1| ≤ δ := hd.2 _
  rw [mul_assoc]
  refine R.cost_distance hh (by positivity) (H.source _).2 (H.feasible _).2.2
    (hf.trans (by linarith [mul_nonneg (Nat.cast_nonneg R.n (α := ℝ)) h0])) (fun i => ?_)
  rw [H.rule]
  exact R.adjusted_cut (H.source j) (H.feasible j).1 hd.1 h0 (abs_sub_le_iff.mp hf).2 i

end Adjusted
end OWMR.Retail
