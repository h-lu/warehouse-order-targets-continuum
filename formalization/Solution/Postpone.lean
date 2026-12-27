module

public import Solution.Delay

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

theorem delay_support {u : R.Process L}
    (hs : ∀ j, R.Reduced (u j).1.1 ∧ R.Allowed (u j).1.1 (u j).1.2 ∧
      (u (j+1)).1.1 = R.nextState (u j).1.1 (u j).1.2 (u j).2)
    (hD : ∀ j, (u j).2 ∈ R.box) (t j : ℕ) :
    R.Allowed (R.delay t u j).1.1 (R.delay t u j).1.2 := by
  have ha := (hs j).2.1
  by_cases hj : j = t
  · subst j
    exact (R.delay_choice u t ha).1
  refine ⟨⟨⟨?_,?_⟩,ha.1.2⟩,ha.2⟩
  · rw [R.delay_front]
    by_cases he : j = t+(L:ℕ)
    · rw [ite_eq_left he]
      unfold excess
      rw [add_max,add_zero]
      refine max_le ?_ ha.1.1.1
      have hf := R.front_shift (u := fun j => (u j).1) (D := fun j => (u j).2)
        (fun j => (hs j).2.2) t
      have hu := (R.X_mem L (w := fun i => (u (t+i.val)).2) (fun i => hD _)).2
      have hfl : R.floorP (u t).1.1 ≤ -((L:ℕ):ℝ) * R.total := min_le_right _ _
      refine le_trans ?_ (Finset.sum_nonneg fun i _ => ha.2 i)
      rw [he,hf]
      linarith
    · rw [ite_eq_right he,add_zero]
      exact ha.1.1.1
  · rw [R.delay_back]
    simp only [delay,ite_eq_right hj,add_zero]
    exact ha.1.1.2.trans (le_add_of_nonneg_right (by
      split
      · exact le_max_right _ _
      · exact le_rfl))

theorem delay_causal {Q : Measure (R.Process L)} (hQ : R.Lawful Q) (t : ℕ) :
    R.CausalChange Q (R.delay t) := by
  refine R.causal_of_past hQ (R.cont_delay t).measurable (R.past_delay t) (fun _ _ => rfl) ?_
  filter_upwards [hQ.2,R.fresh_ae hQ.1] with u hu hd j
  have hs := fun j => R.delay_next t j (u := u) (hu j).2.2
  have ha := R.delay_support hu hd t
  refine ⟨?_,ha j,hs j⟩
  induction j with
  | zero =>
    rcases Nat.eq_zero_or_pos t with ht|ht
    · subst t; rw [R.delay_state]; exact (hu _).1
    · rw [R.delay_eq u (.inl ht)]; exact (hu _).1
  | succ j ih =>
    rw [hs j]
    exact R.next_reduced ih (ha j) (hd _)

theorem postponement_proof : R.postponementGoal := by
  intro L h _ Q hQ t
  refine ⟨R.delay t,R.delay_causal hQ t, ?_⟩
  filter_upwards [hQ.2] with u hu
  refine ⟨(R.delay_state u t).symm,R.delay_choice u t (hu t).2.1,fun j =>
    ⟨rfl,rfl,?_,?_,fun hj => R.delay_eq u hj⟩⟩
  · simp only [order,R.delay_back]; simp only [delay,excess]; ring
  · simp only [cost,allocationCost,R.delay_front]; simp only [delay,excess]
    split <;> ring

end OWMR.Retail
