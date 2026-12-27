module

public import Solution.Conservation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed}

theorem cumulative_inventory (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec))
    (i : Fin R.n) (t m : ℕ) :
    let u := R.run ξ π ω
    (u (t+m)).1.2.1 i = (u t).1.2.1 i +
      (∑ k ∈ Finset.range m, due ((u (t+k)).1.2.2.2 i) ((u (t+k)).2.2 i)) -
      ∑ k ∈ Finset.range m, ω.2 (t+k) i := by
  let u := R.run ξ π ω
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (u (t+m+1)).1.2.1 i = (u (t+m)).1.2.1 i - ω.2 (t+m) i +
        due ((u (t+m)).1.2.2.2 i) ((u (t+m)).2.2 i) := rfl
    dsimp only at ih ⊢
    unfold u at h
    rw [← Nat.add_assoc, h, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

theorem net_inventory (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec))
    (i : Fin R.n) (t m : ℕ) (hm : m ≤ R.lead i) :
    let u := R.run ξ π ω
    (u (t+m)).1.2.1 i - ω.2 (t+m) i = (u t).1.2.1 i +
      (heads ((u t).1.2.2.2 i) m + if (R.lead i:ℕ) ≤ m then (u t).2.2 i else 0) -
      ∑ k ∈ Finset.range (m+1), ω.2 (t+k) i := by
  let u := R.run ξ π ω
  have h := cumulative_due (fun k => (u k).1.2.2.2 i) (fun k => (u k).2.2 i)
    (fun _ => rfl) t m hm
  dsimp only
  rw [R.cumulative_inventory, h, Finset.sum_range_succ, sub_add_eq_sub_sub]

theorem early_eq (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec))
    (i : Fin R.n) {t : ℕ} (ht : t < R.lead i) :
    (R.run ξ π ω t).1.2.1 i - ω.2 t i = R.early ξ ω.2 t i := by
  simpa only [Nat.zero_add, ite_eq_right (not_le.mpr ht), add_zero, R.run_zero,
    early, heads] using R.net_inventory ξ π ω i 0 t ht.le

theorem net_at_receipt (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec))
    (i : Fin R.n) (t : ℕ) :
    let u := R.run ξ π ω
    (u (t+(R.lead i : ℕ))).1.2.1 i - ω.2 (t+(R.lead i : ℕ)) i =
      R.y (u t).1 (u t).2 i - ∑ j ∈ Finset.range ((R.lead i : ℕ)+1), ω.2 (t+j) i := by
  dsimp only
  rw [R.net_inventory ξ π ω i t (R.lead i) le_rfl, heads_full _ (Nat.sub_le _ _),
    ite_eq_left le_rfl, ← add_assoc]
  rfl

theorem timing_proof : R.timingGoal :=
  fun _ ξ => ⟨fun a D => ⟨R.x_step ξ a D,R.E_step ξ a D⟩, fun _ π ω t =>
    ⟨rfl,R.warehouse_arrival ξ π ω t,fun i =>
      ⟨R.early_eq ξ π ω i, R.net_at_receipt ξ π ω i t⟩⟩⟩

end OWMR.Retail
