module

public import Solution.Localization

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {a : ℝ} {f : R.State L → R.Vec}
  {s : R.State L} {D : ℕ → R.Vec}

theorem totalFrom_range {n : ℕ} (x : ℕ → ℝ) (j : ℕ) :
    totalFrom (fun i : Fin n => x i.val) j = ∑ k ∈ Finset.range (n-j), x (j+k) := by
  rw [totalFrom,Fin.sum_univ_eq_sum_range (fun k => if j ≤ k then x k else 0),
    ← Finset.sum_Ico_eq_sum_range,← Finset.sum_filter]
  congr 1
  ext k
  simp [and_comm]

def prefixTotals (R : Retail) (L : ℕ+) (n : ℕ) (D : ℕ → R.Vec) : Tail L :=
  fun k => ∑ i, D (n+k.val) i

theorem prefix_mem (hd : ∀ k, D k ∈ R.box) (L : ℕ+) (n : ℕ) :
    R.prefixTotals L n D ∈ R.past L := fun _ =>
  ⟨R.sum_nonneg (hd _).1,R.sum_le_total (hd _)⟩

theorem walk_tail (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (D : ℕ → R.Vec) (n : ℕ) :
    R.tail (R.fixedWalk a f s D (n+((L:ℕ)-1))) = fromPast a (R.prefixTotals L n D) := by
  let x := R.fixedWalk a f s D
  let y := fun j => (x j,f (x j),a)
  have he (j) : (y (j+1)).1 = R.nextState (y j).1 (y j).2 (D j) := rfl
  funext i
  have ht : i.val + 1 + ((L:ℕ)-1-i.val) = (L:ℕ) := by omega
  have hk := R.coord_shift he (n+i.val) ((L:ℕ)-1-i.val) (laterSlot (L := L) i) ht.le
  rw [later_val,dite_eq_right (by omega),
    show n + i.val + ((L:ℕ)-1-i.val) = n + ((L:ℕ)-1) by omega] at hk
  unfold prefixTotals
  rw [fromPast_eq,totalFrom_range (fun k => ∑ j, D (n+k) j)]
  simpa only [Nat.add_assoc] using! hk

theorem receipt_tail (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (D : ℕ → R.Vec) :
    R.tail (R.fixedWalk a f s D L) = fromPast a (R.prefixTotals L 1 D) := by
  simpa only [show 1+((L:ℕ)-1) = (L:ℕ) by have := L.pos; omega] using R.walk_tail a f s D 1

theorem walk_front (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (D : ℕ → R.Vec) :
    R.front (R.fixedWalk a f s D L) = a + R.X L (fun j => D j.val) := by
  let x := R.fixedWalk a f s D
  let y := fun j => (x j,f (x j),a)
  have he (j) : (y (j+1)).1 = R.nextState (y j).1 (y j).2 (D j) := rfl
  simpa only [zero_add] using! R.front_shift he 0

theorem before_back (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (u : R.Vec) :
    R.back (R.beforeOrder a f s u) = a + ∑ i, u i := R.next_back _ _ _

theorem walk_penultimate (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (D : ℕ → R.Vec) :
    R.front (R.fixedWalk a f s D ((L:ℕ)-1)) =
      R.back s + ∑ k ∈ Finset.range ((L:ℕ)-1), ∑ i, D k i := by
  let x := R.fixedWalk a f s D
  let y := fun j => (x j,f (x j),a)
  have he (j) : (y (j+1)).1 = R.nextState (y j).1 (y j).2 (D j) := rfl
  exact R.front_initial he (Nat.sub_lt L.pos Nat.zero_lt_one)

theorem walk_receipt_step (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (D : ℕ → R.Vec) :
    let y := R.fixedWalk a f s D ((L:ℕ)-1)
    R.fixedWalk a f s D L = R.nextState y (f y,a) (D ((L:ℕ)-1)) := by
  intro y
  conv_lhs => rw [← Nat.sub_add_cancel L.pos]
  rfl

theorem walk_same (a : ℝ) (f : R.State L → R.Vec) (s y : R.State L) (D : ℕ → R.Vec) :
    (R.fixedWalk a f s D L).2 = (R.fixedWalk a f y D L).2 := by
  funext i
  rcases slot_cases i with rfl|⟨j,rfl⟩
  · exact (R.walk_front a f s D).trans (R.walk_front a f y D).symm
  · exact congrFun ((R.receipt_tail a f s D).trans (R.receipt_tail a f y D).symm) j

end OWMR.Retail
