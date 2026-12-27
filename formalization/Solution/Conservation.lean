module

public import Solution.Pipe

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed}

theorem x_step (s : R.Stock L) (a : R.Flow) (D : R.Vec) :
    R.x (R.step s a D) = R.y s a - D := by
  ext i
  simp only [step,x,y,Pi.sub_apply,Pi.add_apply]
  linarith [due_sum (s.2.2.2 i) (a.2 i)]

theorem E_step (s : R.Stock L) (a : R.Flow) (D : R.Vec) :
    R.E (R.step s a D) = R.E s + a.1 - ∑ i, D i := by
  rw [E,R.x_step,E]
  simp only [step,W,y,Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  linarith [due_sum s.2.2.1 a.1]

theorem valid_step {s : R.Stock L} (hs : R.Valid s) {a : R.Flow} (ha : R.Feasible s a)
    (D : R.Vec) : R.Valid (R.step s a D) := by
  have hw := due_nonneg hs.2.1 ha.1
  exact ⟨add_nonneg ha.2.2 hw.1, hw.2, fun i => (due_nonneg (hs.2.2 i) (ha.2.1 i)).2⟩

theorem feasible_zero {s : R.Stock L} (hs : R.Valid s) : R.Feasible s 0 :=
  ⟨le_rfl,le_rfl,by simpa [W] using hs.1⟩

theorem run_zero (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec)) :
    (R.run ξ π ω 0).1 = ξ := rfl

theorem run_step (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.run ξ π ω (t+1)).1 = R.step (R.run ξ π ω t).1 (R.run ξ π ω t).2 (ω.2 t) := rfl

theorem run_valid {ξ : R.Stock L} (hξ : R.Valid ξ) (π : R.Policy L z)
    {ω : z.Ω × (ℕ → R.Vec)} (h : ∀ t, R.Feasible (R.run ξ π ω t).1 (R.run ξ π ω t).2)
    (t : ℕ) : R.Valid (R.run ξ π ω t).1 := by
  induction t with
  | zero => exact hξ
  | succ t ih => exact R.valid_step ih (h t) _

theorem safe_valid {ξ : R.Stock L} (hξ : R.Valid ξ) {S : Set ℝ} {π : R.Policy L z}
    (hπ : R.Safe S π) (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) : R.Valid (R.run ξ π ω t).1 := by
  induction t with
  | zero => exact hξ
  | succ t ih =>
    exact R.valid_step ih (hπ t ω.1 (history R.step ξ π ω t) ih).1 _

theorem safe_admissible {ξ : R.Stock L} (hξ : R.Valid ξ) {S : Set ℝ} {π : R.Policy L z}
    (hπ : R.Safe S π) : R.Admissible S ξ π :=
  Eventually.of_forall fun ω t =>
    hπ t ω.1 (history R.step ξ π ω t) (R.safe_valid hξ hπ ω t)

theorem admissible_univ {ξ : R.Stock L} {S : Set ℝ} {π : R.Policy L z}
    (hπ : R.Admissible S ξ π) : R.Admissible univ ξ π :=
  hπ.mono fun _ h t => ⟨(h t).1, fun _ => mem_univ _⟩

theorem warehouse_arrival (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec))
    (t : ℕ) :
    let u := R.run ξ π ω
    (u (t+(L : ℕ))).1.1 =
      R.W (u (t+((L : ℕ)-1))).1 (u (t+((L : ℕ)-1))).2 + (u t).2.1 := by
  let u := R.run ξ π ω
  have h := due_delayed (fun k => (u k).1.2.2.1) (fun k => (u k).2.1)
    (fun _ => rfl) t
  rw [show t+(L:ℕ) = t+((L:ℕ)-1)+1 by rw [Nat.add_assoc, Nat.sub_add_cancel L.pos]]
  exact congrArg (_ + ·) h

end OWMR.Retail
