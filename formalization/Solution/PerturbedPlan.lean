module

public import Solution.RepairFlows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {w : R.Process L} {l : ℝ}

theorem perturbed_possible (hu : R.PhysicalState (u 0).1.1) (v : R.Process L) (l : ℝ) :
    R.Possible (u 0).1.1 (R.perturbed l u v) := by
  have hv (k : ℕ) : R.PhysicalState (R.perturbedState l u v k) := by
    induction k with
    | zero => exact hu
    | succ k ih => exact R.next_physical ih (R.repair_capped ih _).1 _
  exact ⟨rfl,fun k => ⟨hv k,R.repair_capped (hv k) _,rfl⟩⟩

namespace Possible
variable (P : R.Possible s w)
include P

theorem clipped_pipes (k : ℕ) : (R.clippedState w k).2 = (w k).1.1.2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [clippedState,(P.2 k).2.2,nextState,ih]

theorem clipped_retail (k : ℕ) : (w k).1.1.1 ≤ (R.clippedState w k).1 := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [(P.2 k).2.2]
    exact add_le_add_left (fun i => le_max_left _ _) _

theorem clipped_allowed (k : ℕ) (hr : R.Reduced (R.clippedState w k)) :
    R.Allowed (R.clippedState w k) (R.positivePart w k).1.2 := by
  have ha := (P.2 k).2.1
  refine ⟨⟨⟨?_,?_⟩,fun i => max_le ((ha.2 i).trans (P.clipped_retail k i)) (hr.2 i)⟩,
    fun i => le_max_right _ _⟩
  · rw [front,P.clipped_pipes]
    exact ha.1.1.trans (Finset.sum_le_sum fun _ _ => le_max_left _ _)
  · rw [back,P.clipped_pipes]
    exact ha.1.2

theorem clipped_reduced (hs : R.Reduced s) (hd : ∀ k, (w k).2 ∈ R.box) (k : ℕ) :
    R.Reduced (R.clippedState w k) := by
  induction k with
  | zero => rwa [clippedState,P.1]
  | succ k ih => exact R.next_reduced ih (P.clipped_allowed _ ih) (hd k)

theorem clipped_run (hs : R.Reduced s) (hd : ∀ k, (w k).2 ∈ R.box) :
    R.ReducedRun (fun k => (R.positivePart w k).1) (fun k => (w k).2) :=
  ⟨P.clipped_reduced hs hd,fun k => P.clipped_allowed k (P.clipped_reduced hs hd k),fun _ => rfl⟩

theorem clipped_possible (hs : R.Reduced s) (hd : ∀ k, (w k).2 ∈ R.box) :
    R.Possible s (R.positivePart w) :=
  let A := P.clipped_run hs hd
  ⟨P.1,fun k => ⟨(A.reduced k).1,(A.allowed k).1,A.step k⟩⟩

theorem clipped_cost (hh : h ∈ R.rates) (k : ℕ) :
    R.cost h (R.positivePart w k).1.1 (R.positivePart w k).1.2 ≤
      R.cost h (w k).1.1 (w k).1.2 := by
  simp only [cost,allocationCost,front,positivePart,P.clipped_pipes]
  apply sub_le_sub_right
  exact add_le_add_right (Finset.sum_le_sum fun i _ =>
    by simpa only [min_self] using R.phi_clip hh i ((w k).1.2.1 i) 0) _

theorem terminal_le (U : R.ReducedRun (fun k => (u k).1) (fun k => (u k).2))
    (he : ∀ k, (w k).2 = (u k).2) (hn : 1 ≤ n) :
    R.terminalDistance u w n ≤ R.terminalBound u w n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [terminalDistance,terminalBound,P.clipped_pipes,Nat.add_sub_cancel]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    simp only [clippedState,he,U.step k,nextState,Pi.add_apply,add_sub_add_right_eq_sub]
    have ha : 0 ≤ (u k).1.2.1 i := (U.allowed k).2 i
    simpa only [max_eq_left ha] using abs_max_sub_max_le_abs ((w k).1.2.1 i) ((u k).1.2.1 i) 0

end Possible
end OWMR.Retail
