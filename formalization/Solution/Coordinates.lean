module

public import Solution.Project

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

theorem lifted_heads (h : ℝ) (s : R.State L) (j : Fin L) :
    heads (R.liftState h s).2.2.1 j.val = R.front s - s.2 j := by
  suffices ∀ k, ∀ hk : k < (L:ℕ),
      heads (R.liftState h s).2.2.1 k = R.front s - s.2 ⟨k,hk⟩ from this j j.isLt
  intro k
  induction k with
  | zero => intro hk; simp [front]
  | succ k ih =>
    intro hk
    let i : Fin ((L:ℕ)-1) := ⟨k,by omega⟩
    rw [heads_succ _ i,ih (by omega)]
    change R.front s - s.2 ⟨k,_⟩ + (s.2 ⟨k,_⟩ - s.2 ⟨k+1,_⟩) = _
    ring

theorem lift_valid (h : ℝ) {s : R.State L} (hs : R.PhysicalState s) :
    R.Valid (R.liftState h s) := by
  refine ⟨sub_nonneg.mpr hs.1, fun j => sub_nonneg.mpr (hs.2 ?_), le_rfl⟩
  exact Nat.le_succ j.val

theorem project_lift (h : ℝ) (s : R.State L) : R.project h (R.liftState h s) = s := by
  have he : (R.project h (R.liftState h s)).1 = s.1 := by
    ext i
    simp [R.project_r,x,liftState]
  refine Prod.ext he (funext fun j => ?_)
  rw [R.project_b, he, R.lifted_heads]
  simp only [liftState]
  ring

theorem front_le_at {s : R.State L} (hs : R.PhysicalState s) (j : Fin L) :
    s.2 j ≤ R.front s := hs.2 (Nat.zero_le _)

theorem back_le_at {s : R.State L} (hs : R.PhysicalState s) (j : Fin L) :
    R.back s ≤ s.2 j := hs.2 (show j.val ≤ (L:ℕ)-1 by omega)

theorem back_le_front {s : R.State L} (hs : R.PhysicalState s) : R.back s ≤ R.front s :=
  R.back_le_at hs ⟨0,L.pos⟩

theorem next_back (s : R.State L) (a : R.Action) (D : R.Vec) :
    R.back (R.nextState s a D) = a.2 + ∑ i, D i := by
  simp only [back,nextState,dite_eq_right (show ¬(L:ℕ)-1+1 < (L:ℕ) by omega)]

theorem next_coord_le {s : R.State L} {a : R.Action} (hs : R.PhysicalState s)
    (ha : R.Free s a) (D : R.Vec) (j : Fin L) :
    (R.nextState s a D).2 j ≤ R.front s + ∑ i, D i := by
  unfold nextState
  dsimp only
  apply add_le_add_left
  split_ifs
  · exact R.front_le_at hs _
  · exact ha.2.trans (R.back_le_front hs)

theorem next_physical {s : R.State L} {a : R.Action} (hs : R.PhysicalState s)
    (ha : R.Free s a) (D : R.Vec) : R.PhysicalState (R.nextState s a D) := by
  constructor
  · refine (R.next_coord_le hs ha D ⟨0,L.pos⟩).trans ?_
    simp only [nextState, Pi.add_apply,Finset.sum_add_distrib]
    exact add_le_add_left ha.1 _
  intro i j hij
  simp only [nextState]
  apply add_le_add_left
  have h := Fin.le_def.mp hij
  split_ifs with hj hi
  · exact hs.2 (Nat.succ_le_succ h)
  · omega
  · exact ha.2.trans (R.back_le_at hs _)
  · exact le_rfl

theorem next_reduced {s : R.State L} {a : R.Action} (hs : R.Reduced s)
    (ha : R.Allowed s a) {D : R.Vec} (hD : D ∈ R.box) : R.Reduced (R.nextState s a D) :=
  ⟨R.next_physical hs.1 ha.1.1 D, add_nonneg ha.2 hD.1⟩

theorem cost_nonneg {s : R.State L} {a : R.Action} {h : ℝ} (hh : h ∈ R.rates)
    (ha : R.Free s a) : 0 ≤ R.cost h s a := R.allocation_nonneg hh ha.1

theorem coordinates_proof : R.coordinatesGoal := by
  intro L h hh
  refine ⟨(R.cont_project h).measurable,(R.cont_liftState h).measurable,
    R.cont_decode.measurable, fun s hs => ⟨R.lift_valid h hs, R.project_lift h s,
      fun a ha => ⟨R.cost_nonneg hh ha,R.next_physical hs ha⟩⟩, ?_,
    fun _ hs _ ha _ hD => R.next_reduced hs ha hD⟩
  intro ξ hξ
  exact ⟨R.physical_project h hξ,R.project_back h ξ,R.feasible_decode h ξ,
    R.encode_decode h ξ,fun q hq => ⟨R.decode_encode h ξ q,R.capped_encode h hq,
      R.encode_back h ξ q,R.encode_W h ξ q,R.shifted_cost h ξ q,
      fun D => ⟨R.valid_step hξ hq D,R.project_step h ξ q D⟩⟩⟩

end OWMR.Retail
