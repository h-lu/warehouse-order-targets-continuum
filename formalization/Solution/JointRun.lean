module

public import Solution.Fill

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

structure ReducedRun (R : Retail) {L : ℕ+} (X : ℕ → R.Pair L) (D : ℕ → R.Vec) : Prop where
  reduced : ∀ t, R.Reduced (X t).1
  allowed : ∀ t, R.Allowed (X t).1 (X t).2
  step : ∀ t, (X (t+1)).1 = R.nextState (X t).1 (X t).2 (D t)

structure JointRun (R : Retail) {L : ℕ+} (u : R.Joint L) : Prop where
  box : ∀ t, (u t).2 ∈ R.box
  left : R.ReducedRun (fun t => (u t).1.1) (fun t => (u t).2)
  right : R.ReducedRun (fun t => (u t).1.2) (fun t => (u t).2)

theorem Coupled.runs (hq : R.Coupled Q) : ∀ᵐ u ∂Q, R.JointRun u := by
  filter_upwards [R.fresh_ae hq.1,ae_of_ae_map R.measurable_one.aemeasurable hq.2.1.2,
    ae_of_ae_map R.measurable_two.aemeasurable hq.2.2.2] with u hd h₁ h₂
  exact ⟨hd,⟨fun j => (h₁ j).1,fun j => (h₁ j).2.1,fun j => (h₁ j).2.2⟩,
    ⟨fun j => (h₂ j).1,fun j => (h₂ j).2.1,fun j => (h₂ j).2.2⟩⟩

theorem ReducedRun.q_nonneg (H : R.ReducedRun X D) (j : ℕ) : 0 ≤ R.quantity (X j) :=
  sub_nonneg.mpr (H.allowed j).1.1.2

theorem ReducedRun.res_nonneg (H : R.ReducedRun X D) (j : ℕ) : 0 ≤ R.residual (X j) :=
  sub_nonneg.mpr (H.allowed j).1.1.1

theorem ReducedRun.received (H : R.ReducedRun X D) (t : ℕ) :
    R.onHand (X (t+(L:ℕ))).1 = R.residual (X (t+((L:ℕ)-1))) + R.quantity (X t) := by
  let n := (L:ℕ)-1
  have hn : n+1 = (L:ℕ) := Nat.sub_add_cancel L.pos
  have hj : t+n+1 = t+(L:ℕ) := by omega
  have hx := R.coord_shift H.step t n (⟨0,L.pos⟩ : Fin L) (by simp [n])
  simp only [zero_add,dite_eq_left (show n < (L:ℕ) by omega)] at hx
  have hz : R.front (X (t+n)).1 = R.back (X t).1 +
      ∑ k ∈ Finset.range n, ∑ i, D (t+k) i := hx
  have he : (X (t+(L:ℕ))).1.1 = (X (t+n)).2.1 + D (t+n) := by
    rw [← hj,H.step]; rfl
  unfold onHand residual quantity order
  rw [R.front_shift H.step,R.X_last L (fun k => D (t+k)),he,hz]
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  unfold n
  ring

theorem JointRun.mid (H : R.JointRun u) :
    R.ReducedRun (R.midPair u) (fun t => (u t).2) := by
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have he : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have hu (t) : (R.midPair u t).1 = (1/2:ℝ) • (u t).1.1.1 + (1/2:ℝ) • (u t).1.2.1 :=
    smul_add _ _ _
  have hv (t) : (R.midPair u t).2 = (1/2:ℝ) • (u t).1.1.2 + (1/2:ℝ) • (u t).1.2.2 :=
    smul_add _ _ _
  constructor
  · intro t
    rw [hu]
    exact R.convex_reduced L (H.left.reduced t) (H.right.reduced t) hp hp he
  · intro t
    rw [hu,hv]
    exact R.mix_allowed (H.left.allowed t) (H.right.allowed t) hp hp
  intro t
  rw [hu,hu,hv,R.mix_next _ _ _ _ he]
  exact congrArg₂ (fun x y => (1/2:ℝ) • x + (1/2:ℝ) • y) (H.left.step t) (H.right.step t)

end OWMR.Retail
