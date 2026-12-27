module

public import Solution.PipeCaps

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {D : R.Vec}
    {P B h c : ℝ} {M S K : ℝ → ℝ} {V : R.State L → ℝ}

theorem box_norm (hP : 0 < P) (hB : P + R.LA L + R.total < B)
    (hs : s ∈ R.compactStates L P B) : ‖s‖ ≤ B := by
  have ht := lt_of_le_of_lt (le_add_of_nonneg_right R.total_pos.le) hB
  have hb := ((add_pos hP (R.LA_pos L)).trans ht).le
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hb).mpr fun i =>
    (abs_of_nonneg (hs.1.2 i)).le.trans (hs.2.2.2 i))
      ((R.pipe_norm hP hs.1 hs.2.1 (R.profile_iff.mpr hs.2.2.1)).trans ht.le)

theorem closed_states (L : ℕ+) (P B : ℝ) : IsClosed (R.compactStates L P B) := by
  unfold compactStates
  simp only [ofPred_and,ofPred_forall]
  exact (R.closed_reduced L).inter ((isClosed_le continuous_const R.cont_back).inter
    ((isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)))

theorem compact_box (hP : 0 < P) (hB : P + R.LA L + R.total < B) :
    IsCompact (R.compactStates L P B) ∧ (R.compactStates L P B).Nonempty := by
  refine ⟨(isCompact_closedBall (0 : R.State L) B).of_isClosed_subset
    (R.closed_states _ _ _) (fun s hs => ?_),0,R.zero_reduced _,neg_nonpos.mpr (R.LA_pos _).le,
    fun j => (R.reset_zero L).2.2 j |>.trans (le_add_of_nonneg_left hP.le),fun i => ?_⟩
  · simpa using R.box_norm hP hB hs
  · exact (add_pos (add_pos hP (R.LA_pos L)) R.total_pos).le.trans hB.le

theorem bounded_next (hs : R.Reduced s)
    (hb : -R.LA L ≤ a.2) (hp : a.2 ≤ P) (hv : ∀ i, a.1 i + R.total ≤ B)
    (hc : R.Profile (P + R.LA L) s) (ha : R.Allowed s a) (hd : D ∈ R.box) :
    R.nextState s a D ∈ R.compactStates L P B := by
  refine ⟨R.next_reduced hs ha hd,?_,R.profile_iff.mp
    (R.profile_next hc (by simpa using hp) hd),fun i => ?_⟩
  · rw [R.next_back]
    exact hb.trans (le_add_of_nonneg_right (R.sum_nonneg hd.1))
  · exact (add_le_add_right ((R.coord_le_sum hd.1 i).trans (R.sum_le_total hd)) _).trans (hv i)

theorem compact_next (H : R.Equation h c V P M S K) (hB : R.LargeBox L P M B)
    (hs : s ∈ R.compactStates L P B) (ha : R.Optimal h c V s a) (hd : D ∈ R.box) :
    R.nextState s a D ∈ R.compactStates L P B := by
  have hb := H.2.2.2.2 _ hs.1 _ ha
  have hc := R.profile_iff.mpr hs.2.2.1
  refine R.bounded_next hs.1 ((le_min hs.2.1 (by rw [neg_mul]; exact le_rfl)).trans hb.1)
    hb.2.1 (fun i => ?_) hc ha.1 hd
  exact (add_le_add_left ((R.coord_le_sum ha.1.2 i).trans
    (hb.2.2 _ (R.pipe_norm H.2.2.1 hs.1 hs.2.1 hc))) _).trans hB.split.le

end OWMR.Retail
