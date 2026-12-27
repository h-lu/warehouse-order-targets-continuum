module

public import Solution.RestartPlan

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {D : ℕ → R.Vec} {x y : ℕ → R.Pair L} {T : ℕ}

/-- Withhold shipments through the last date before the first simulated order
arrives. Purchase decisions match in postorder coordinates from the restart. -/
structure Shadows (D : ℕ → R.Vec) (T : ℕ) (x y : ℕ → R.Pair L) : Prop where
  box : ∀ t, D t ∈ R.box
  source : ∀ t, R.Capped (x t).1 (x t).2
  stepX : ∀ t, (x (t+1)).1 = R.nextState (x t).1 (x t).2 (D (T+t))
  stepY : ∀ t, (y (t+1)).1 = R.nextState (y t).1 (y t).2 (D t)
  valid : R.PhysicalState (y 0).1
  readyR : (x 0).1.1 ≤ (y 0).1.1 + R.cumulative D T
  readyB : R.back (x 0).1 ≤ R.back (y 0).1 + ∑ i, R.cumulative D T i
  held : ∀ t < T+(L:ℕ), (y t).2.1 = (y 0).1.1 + R.cumulative D t
  skipped : ∀ t < T, (y t).2.2 = R.back (y 0).1 + ∑ i, R.cumulative D t i
  matched : ∀ j, (y (T+j)).2.2 = (x j).2.2
  copied : ∀ j, (L:ℕ) ≤ j → (y (T+j)).2.1 = (x j).2.1

variable {R}

theorem Shadows.stock (hs : R.Shadows D T x y) {t : ℕ} (ht : t ≤ T+(L:ℕ)) :
    (y t).1.1 = (y 0).1.1 + R.cumulative D t := by
  cases t with
  | zero => simp
  | succ t =>
    rw [hs.stepY]
    simp only [nextState,hs.held _ (Nat.lt_of_succ_le ht),R.cum_step,add_assoc]

theorem Shadows.back (hs : R.Shadows D T x y) {t : ℕ} (ht : t ≤ T) :
    R.back (y t).1 = R.back (y 0).1 + ∑ i, R.cumulative D t i := by
  cases t with
  | zero => simp
  | succ t =>
    rw [hs.stepY,R.next_back,hs.skipped _ (Nat.lt_of_succ_le ht),R.cum_step]
    simp only [Pi.add_apply,Finset.sum_add_distrib,add_assoc]

theorem Shadows.upper (hs : R.Shadows D T x y) (j : ℕ) :
    R.back (x j).1 ≤ R.back (y (T+j)).1 := by
  cases j with
  | zero => rw [Nat.add_zero,hs.back le_rfl]; exact hs.readyB
  | succ j =>
    rw [← Nat.add_assoc,hs.stepX,hs.stepY,R.next_back,R.next_back,hs.matched]

theorem Shadows.purchase (hs : R.Shadows D T x y) (t : ℕ) : (y t).2.2 ≤ R.back (y t).1 := by
  rcases lt_or_ge t T with ht|ht
  · rw [hs.back ht.le,hs.skipped t ht]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [hs.matched]
  exact (hs.source j).1.2.trans (hs.upper j)

theorem Shadows.cap (hs : R.Shadows D T x y) (j : ℕ) :
    (x j).1.1 ≤ (y (T+j)).1.1 := by
  induction j with
  | zero =>
    rw [Nat.add_zero,hs.stock (Nat.le_add_right _ _)]
    exact hs.readyR
  | succ j ih =>
    rw [← Nat.add_assoc,hs.stepX,hs.stepY]
    simp only [nextState]
    apply add_le_add_left
    rcases lt_or_ge j (L:ℕ) with h|h
    · rw [hs.held _ (by omega),← hs.stock (by omega)]
      exact (hs.source _).2.trans ih
    rw [hs.copied j h]

theorem Shadows.receipt (hs : R.Shadows D T x y) {j : ℕ} (hj : (L:ℕ) ≤ j) :
    R.front (y (T+j)).1 = R.front (x j).1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm (L:ℕ) k,← Nat.add_assoc,R.front_shift hs.stepY,R.front_shift hs.stepX,
    hs.matched]
  simp only [Nat.add_assoc]

theorem Shadows.free (hs : R.Shadows D T x y) {t : ℕ} (ht : R.PhysicalState (y t).1) :
    R.Free (y t).1 (y t).2 := by
  refine ⟨?_,hs.purchase t⟩
  rcases lt_or_ge t (T+(L:ℕ)) with h|h
  · rw [hs.held _ h,← hs.stock h.le]; exact ht.1
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
  rw [hs.receipt (by omega),hs.copied _ (by omega)]
  exact (hs.source j).1.1

theorem Shadows.constraints (hs : R.Shadows D T x y) (t : ℕ) :
    R.PhysicalState (y t).1 ∧ R.Capped (y t).1 (y t).2 := by
  have hphys : R.PhysicalState (y t).1 := by
    induction t with
    | zero => exact hs.valid
    | succ t ih =>
      rw [hs.stepY]
      exact R.next_physical ih (hs.free ih) _
  refine ⟨hphys,hs.free hphys,?_⟩
  · rcases lt_or_ge t (T+(L:ℕ)) with h|h
    · rw [hs.held _ h,← hs.stock h.le]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
    rw [hs.copied j (by omega)]
    exact (hs.source j).2.trans (hs.cap j)

end OWMR.Retail
