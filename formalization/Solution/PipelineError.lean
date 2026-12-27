module

public import Solution.JointRun

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

/-- The change in the order coordinate arriving at a date. -/
def arriving (L : ℕ+) (e : ℕ → ℝ) (j : ℕ) := if (L:ℕ) ≤ j then e (j-(L:ℕ)) else 0

@[simp] theorem arriving_receipt (L : ℕ+) (e : ℕ → ℝ) (t : ℕ) :
    arriving L e (t+(L:ℕ)) = e t := by simp [arriving]

theorem arriving_early (hj : j < (L:ℕ)) (e : ℕ → ℝ) : arriving L e j = 0 := by
  simp [arriving,hj.not_ge]

theorem arriving_zero (L : ℕ+) (e : ℕ → ℝ) (i : Fin L) :
    arriving L e (0+i.val) = 0 := arriving_early (by simp) _

def previous {A : Type*} [Zero A] (d : ℕ → A) (j : ℕ) : A :=
  if j = 0 then 0 else d (j-1)

@[simp] theorem previous_zero {A : Type*} [Zero A] (d : ℕ → A) : previous d 0 = 0 := by
  simp [previous]

@[simp] theorem previous_succ {A : Type*} [Zero A] (d : ℕ → A) (j : ℕ) :
    previous d (j+1) = d j := by simp [previous]

variable (R)

/-- Simultaneous changes to the postorder coordinate and postdispatch deficits. -/
def altered (X : ℕ → R.Pair L) (e : ℕ → ℝ) (d : ℕ → R.Vec) (j : ℕ) : R.Pair L :=
  (((X j).1.1 + previous d j,fun i => (X j).1.2 i + arriving L e (j+i.val)),
    (X j).2.1 + d j,(X j).2.2 + e j)

theorem altered_init (X : ℕ → R.Pair L) (e : ℕ → ℝ) (d : ℕ → R.Vec) :
    (R.altered X e d 0).1 = (X 0).1 := by
  simp only [altered,previous_zero,add_zero,arriving_zero]

theorem altered_front (X : ℕ → R.Pair L) (e : ℕ → ℝ) (d : ℕ → R.Vec) (j) :
    R.front (R.altered X e d j).1 = R.front (X j).1 + arriving L e j := rfl

theorem altered_back (X : ℕ → R.Pair L) (e : ℕ → ℝ) (d : ℕ → R.Vec) (j) :
    R.back (R.altered X e d j).1 = R.back (X j).1 + previous e j := by
  cases j with
  | zero => rw [R.altered_init,previous_zero,add_zero]
  | succ j =>
    simp only [back,altered,previous_succ,show j+1+((L:ℕ)-1) = j+(L:ℕ) by have := L.pos; omega,
      arriving_receipt]

theorem altered_order (X : ℕ → R.Pair L) (e : ℕ → ℝ) (d : ℕ → R.Vec) (j) :
    R.quantity (R.altered X e d j) = R.quantity (X j) - e j + previous e j := by
  unfold quantity order
  rw [R.altered_back]
  simp only [altered]
  ring

theorem altered_step (H : ∀ j, (X (j+1)).1 = R.nextState (X j).1 (X j).2 (D j))
    (e : ℕ → ℝ) (d : ℕ → R.Vec) (j : ℕ) :
    (R.altered X e d (j+1)).1 = R.nextState (R.altered X e d j).1 (R.altered X e d j).2 (D j) := by
  simp only [altered,previous_succ,H,nextState]
  refine Prod.ext (add_right_comm _ _ _) (funext fun i => ?_)
  by_cases hi : i.val + 1 < (L:ℕ)
  · simp only [dite_eq_left hi,show j+1+i.val = j+(i.val+1) by omega]; ring
  · simp only [dite_eq_right hi,show j+1+i.val = j+(L:ℕ) by omega,arriving_receipt]; ring

end OWMR.Retail
