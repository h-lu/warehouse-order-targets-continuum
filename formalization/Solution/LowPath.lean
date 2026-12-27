module

public import Solution.GridRule

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {h : ℝ} {C : R.Control L} {J N T k t : ℕ}
  {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
  {D : ℕ → R.Vec} {x : ℕ → R.Pair L}

/-- From an arbitrary physical start, idle until all deficits are nonnegative and
both sets of pipelines are empty. Order at the low endpoint for L+1 decisions. -/
structure LowPath (R : Retail) {L : ℕ+} (D : ℕ → R.Vec) (N : ℕ) (x : ℕ → R.Pair L) : Prop where
  box : R.InBox D
  step : ∀ j, (x (j+1)).1 = R.nextState (x j).1 (x j).2 (D j)
  valid : ∀ j, R.PhysicalState (x j).1
  ready : ∀ i, ‖(x 0).1‖ ≤ R.cumulative D N i
  wait : ∀ j < N, (x j).2 = R.idleAction (x j).1
  reset : ∀ j, N ≤ j → j < N+(L:ℕ)+1 → R.ready (-R.LA L) (x j).1 →
    (x j).2 = R.lowReset (x j).1

theorem Control.grid_rule_act (C : R.Control L) (A : R.AdaptedPath (C.rounded J)) (h : ℝ)
    (ξ : R.Stock L) (ω : z.Ω × (ℕ → R.Vec)) (j : ℕ) :
    let π := C.gridRule h A
    (R.transformed h ξ π ω j).2 =
      C.checked J (R.transformed h ξ π ω j).1 (C.request h J (history R.step ξ π ω j)) :=
  R.encode_decode _ _ _

theorem knows_entry (ht : ∀ j, N ≤ j ↔ ω ∈ R.filled z ‖R.project h ξ‖ (R.waitLength L) j)
    (π : R.Policy L z) (j k : ℕ) :
    R.begun h k (history R.step ξ π ω j) ↔ N+k ≤ j := by
  rw [R.begun_history,← ht]; omega

theorem Control.low_path (C : R.Control L) (hJ : 2 ≤ J) (A : R.AdaptedPath (C.rounded J))
    (hξ : R.Valid ξ) (hd : R.InBox ω.2)
    (ht : ∀ j, N ≤ j ↔ ω ∈ R.filled z ‖R.project h ξ‖ (R.waitLength L) j) :
    R.LowPath ω.2 N (R.transformed h ξ (C.gridRule h A) ω) := by
  let π : R.Policy L z := C.gridRule h A
  let x := R.transformed h ξ π ω
  have he := knows_entry ht π
  have hv (j) : R.PhysicalState (x j).1 :=
    R.physical_project h (R.safe_valid hξ (C.grid_safe h A) ω j)
  have ha (j) : (x j).2 = C.checked J (x j).1 (C.request h J (history R.step ξ π ω j)) :=
    C.grid_rule_act A _ _ _ _
  have hs (j) : R.project h (history R.step ξ π ω j).1 = (x j).1 := rfl
  refine ⟨hd,R.transformed_step _ _ _ _,hv,((ht N).mp le_rfl).2,fun j hj => ?_,fun j hj hu hr => ?_⟩
  · change (x j).2 = R.idleAction (x j).1
    rw [ha,request,ite_eq_right (mt (he _ _).mp (by omega)),ite_eq_right (mt (he _ _).mp (by omega)),hs]
    exact C.check_eq (C.listed_idle J (hv j))
  · change (x j).2 = R.lowReset (x j).1
    rw [ha,request,ite_eq_right (mt (he _ _).mp (by omega)),ite_eq_left ((he _ _).mpr (by omega)),hs]
    exact C.check_eq (C.listed_low hJ ⟨hv j,hr.1⟩ hr.2)

namespace LowPath
variable (P : R.LowPath D N x)
include P

theorem waiting {j} (hj : j ≤ N) :
    (x j).1.1 = (x 0).1.1 + R.cumulative D j ∧
    R.back (x j).1 = R.back (x 0).1 + ∑ i, R.cumulative D j i := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hr,hb⟩ := ih (by omega)
    rw [P.step,P.wait _ hj,R.next_back,R.cum_step]
    simp only [idleAction,nextState,hr,hb,Pi.add_apply,Finset.sum_add_distrib,add_assoc,and_self]

theorem entry : R.ready (-R.LA L) (x N).1 := by
  obtain ⟨hr,hb⟩ := P.waiting le_rfl
  rw [Retail.ready,hr,hb]
  obtain ⟨i⟩ := R.index_exists
  refine ⟨fun j => ?_,?_⟩
  · change 0 ≤ (x 0).1.1 j + R.cumulative D N j
    linarith [(neg_le_abs _).trans ((norm_le_pi_norm (x 0).1.1 j).trans
      ((norm_fst_le _).trans (P.ready j)))]
  · have he := (neg_le_abs _).trans ((R.back_norm (x 0).1).trans ((norm_snd_le _).trans
      ((P.ready i).trans (R.coord_le_sum (R.cum_nonneg P.box _) i))))
    linarith [R.LA_pos L]

theorem through {j} (hj : N ≤ j) (hj' : j ≤ N+(L:ℕ)+1) : R.ready (-R.LA L) (x j).1 := by
  induction j, hj using Nat.le_induction with
  | base => exact P.entry
  | succ j hj ih =>
    have hp := ih (by omega)
    have hr : R.Reduced (x j).1 := ⟨P.valid _,hp.1⟩
    rw [P.step,P.reset _ hj hj' hp,Retail.ready,R.next_back]
    exact ⟨(R.next_reduced hr (lowReset_spec hr hp.2).1 (P.box _)).2,
      le_add_of_nonneg_right (R.sum_nonneg (P.box j).1)⟩

theorem period {j} (hj : j ∈ Finset.Ico N (N+(L:ℕ)+1)) :
    (x j).2.2 = -R.LA L ∧ 0 ≤ (x j).2.1 ∧ (∑ i, (x j).2.1 i) = max (R.front (x j).1) 0 := by
  obtain ⟨ht,ht'⟩ := Finset.mem_Ico.mp hj
  have he := P.through ht ht'.le
  rw [P.reset _ ht ht' he]
  have hr := lowReset_spec ⟨P.valid _,he.1⟩ he.2
  exact ⟨rfl,hr.1.2,hr.2⟩

end LowPath
end OWMR.Retail
