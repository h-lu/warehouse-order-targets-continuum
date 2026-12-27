module

public import Solution.OrderBound

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {D : ℕ → R.Vec} {x : ℕ → R.Pair L}
  {B P : ℝ} {M : ℝ → ℝ}

/-- A deterministic trajectory including the bounds that hold for all minimizing actions. -/
structure Controlled (P : ℝ) (M : ℝ → ℝ) (D : ℕ → R.Vec) (x : ℕ → R.Pair L) : Prop where
  demand : ∀ t, D t ∈ R.box
  step : ∀ t, (x (t+1)).1 = R.nextState (x t).1 (x t).2 (D t)
  state : ∀ t, R.Reduced (x t).1
  action : ∀ t, R.Allowed (x t).1 (x t).2
  bounds : ∀ t, R.ActionBounds P M (x t).1 (x t).2

def pipeBound (L : ℕ+) (P B : ℝ) : ℝ := max P B + R.volumeCap L

def pathBound (L : ℕ+) (P : ℝ) (M : ℝ → ℝ) (B : ℝ) :=
  max (R.pipeBound L P B) (M (R.pipeBound L P B) + R.total)

namespace Controlled

variable {R}

theorem last (H : R.Controlled P M D x) (hb : ‖(x 0).1.2‖ ≤ B) (t : ℕ) :
    -R.pipeBound L P B ≤ R.back (x t).1 ∧ -R.pipeBound L P B ≤ (x t).2.2 := by
  have hB := (norm_nonneg _).trans hb
  have hA := R.volumeCap_pos L
  have hu : B ≤ R.pipeBound L P B := (le_max_right _ _).trans (le_add_of_nonneg_right hA.le)
  have hv : R.volumeCap L ≤ R.pipeBound L P B :=
    le_add_of_nonneg_left (hB.trans (le_max_right _ _))
  induction t with
  | zero =>
    have hl := (abs_le.mp (((R.back_norm _).trans hb).trans hu)).1
    exact ⟨hl,(le_min hl (by rw [neg_mul]; exact neg_le_neg hv)).trans (H.bounds _).1⟩
  | succ t ih =>
    have hl : -R.pipeBound L P B ≤ R.back (x (t+1)).1 := by
      rw [H.step,R.next_back]
      exact ih.2.trans (le_add_of_nonneg_right (R.sum_nonneg (H.demand _).1))
    exact ⟨hl,(le_min hl (by rw [neg_mul]; exact neg_le_neg hv)).trans (H.bounds _).1⟩

theorem first (H : R.Controlled P M D x) (hb : ‖(x 0).1.2‖ ≤ B) (t : ℕ) :
    R.front (x t).1 ≤ R.pipeBound L P B := by
  rcases lt_or_ge t (L:ℕ) with ht|ht
  · rw [R.front_initial H.step ht]
    refine add_le_add ((le_abs_self _).trans (((norm_le_pi_norm _ _).trans hb).trans
      (le_max_right _ _))) ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range t, R.total := Finset.sum_le_sum fun _ _ => R.sum_le_total (H.demand _)
      _ = t * R.total := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) R.total_pos.le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm,R.front_shift H.step]
    exact add_le_add ((H.bounds k).2.1.trans (le_max_left _ _))
      (R.X_mem _ (fun i => H.demand _)).2

theorem pipes (H : R.Controlled P M D x) (hb : ‖(x 0).1.2‖ ≤ B) (t : ℕ) :
    ‖(x t).1.2‖ ≤ R.pipeBound L P B := by
  have hB := (norm_nonneg _).trans hb
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (hB.trans (le_max_right _ _))
    (R.volumeCap_pos L).le)).mpr (fun i => abs_le.mpr ⟨?_,?_⟩)
  · exact (H.last hb t).1.trans (R.back_le_at (H.state t).1 i)
  · exact (R.front_le_at (H.state t).1 i).trans (H.first hb t)

theorem norm (H : R.Controlled P M D x) (hb : ‖(x 0).1‖ ≤ B) (t : ℕ) :
    ‖x t‖ ≤ R.pathBound L P M B := by
  have hb' := (norm_snd_le _).trans hb
  let K := R.pathBound L P M B
  have hP : R.pipeBound L P B ≤ K := le_max_left _ _
  have hM : M (R.pipeBound L P B) + R.total ≤ K := le_max_right _ _
  have hB : max P B ≤ R.pipeBound L P B := le_add_of_nonneg_right (R.volumeCap_pos L).le
  have hv (j) (i : Fin R.n) : |(x j).2.1 i| ≤ M (R.pipeBound L P B) :=
    (abs_of_nonneg ((H.action j).2 i)).le.trans ((R.coord_le_sum (H.action j).2 i).trans
      ((H.bounds j).2.2 _ (H.pipes hb' j)))
  refine R.pair_bound (H.state _).1 (H.action _).1.1 (fun i => ?_)
    (((R.front_norm _).trans (H.pipes hb' t)).trans hP)
    (fun i => (hv t i).trans ((le_add_of_nonneg_right R.total_pos.le).trans hM))
    (abs_le.mpr ⟨(neg_le_neg hP).trans (H.last hb' t).2,(H.bounds _).2.1.trans
      ((le_max_left _ _).trans (hB.trans hP))⟩)
  cases t with
  | zero => exact (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans
      (hb.trans ((le_max_right _ _).trans (hB.trans hP))))
  | succ j =>
    rw [H.step]
    exact (abs_add_le _ _).trans ((add_le_add (hv j i)
      ((norm_le_pi_norm _ i).trans (R.norm_day (H.demand _)))).trans hM)

end Controlled
end OWMR.Retail
