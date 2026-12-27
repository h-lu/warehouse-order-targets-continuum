module

public import Solution.WalkLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e c : ℝ} {V : R.State L → ℝ}
  {f : R.State L → R.Vec} {s : R.State L} {D : ℕ → R.Vec} {u : R.Vec}

structure Arrived (R : Retail) {L : ℕ+} (a e : ℝ) (s : R.State L) : Prop where
  mem : s ∈ R.fixedSet L a
  generated : R.tail s ∈ R.generated L a
  bound : R.front s ≤ R.d + e
  slack : R.front s < ∑ i, s.1 i
  cap : ∀ i, R.front s ≤ s.1 i + e

theorem SmallOffset.arrived (H : R.SmallOffset L h r e)
    (hz : R.tail s ∈ R.generated L (R.edge L + e)) {v : R.Vec} (hv : 0 ≤ v) (hu : u ∈ R.box) :
    R.Arrived (R.edge L + e) e (R.nextState s (v,R.edge L + e) u) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := R.singleCap_proof L h r e H _ hz v hv u hu
  rw [← R.fixedNext_tail]
  exact ⟨h₁,h₂,h₃.trans (sub_le_self _ (sub_nonneg.mpr (R.sum_le_total hu))),
    h₄.trans_le (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hv i)),
    fun i => (h₅ i).trans (add_le_add_left (le_add_of_nonneg_left (hv i)) _)⟩

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (F : R.FixedSelector h (R.edge L + e) c V f)
  (hs : s ∈ R.fixedSet L (R.edge L + e)) (hu : u ∈ R.box) (hd : ∀ k, D k ∈ R.box)
include H F hs hu hd

theorem arrivals (j : ℕ) :
    R.Arrived (R.edge L + e) e
      (R.fixedWalk (R.edge L + e) f (R.beforeOrder (R.edge L + e) f s u) D j) := by
  induction j with
  | zero =>
    have hx := F.walk_mem H.coord.2.le hs (D := fun _ => R.A) (fun _ => ⟨R.A_nonneg,le_rfl⟩) L
    have hz : R.tail (R.fixedWalk (R.edge L + e) f s (fun _ => R.A) L) ∈
        R.generated L (R.edge L + e) := by
      rw [R.receipt_tail]
      exact R.high_generated _ _
    exact H.arrived hz (F.2 _ hx).1.2 hu
  | succ j ih => exact H.arrived ih.generated (F.2 _ ih.mem).1.2 (hd j)

theorem endpoint :
    let y := R.atReceipt (R.edge L + e) f s u D
    R.Arrived (R.edge L + e) e y ∧ R.front y = R.edge L + e + R.X L (fun i => D i.val) ∧
      R.tail y = fromPast (R.edge L + e) (R.prefixTotals L 1 D) :=
  ⟨H.arrivals F hs hu hd L,R.walk_front _ _ _ _,R.receipt_tail _ _ _ _⟩

end SmallOffset

theorem pre_front (R : Retail) (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (u : R.Vec)
    (D : ℕ → R.Vec) :
    R.front (R.fixedWalk a f (R.beforeOrder a f s u) D ((L:ℕ)-1)) =
      a + (∑ i, u i) + ∑ k ∈ Finset.range ((L:ℕ)-1), ∑ i, D k i := by
  rw [R.walk_penultimate,R.before_back]

theorem pre_tail (R : Retail) (a : ℝ) (f : R.State L → R.Vec) (s : R.State L)
    (D : ℕ → R.Vec) :
    R.tail (R.fixedWalk a f s D ((L:ℕ)-1)) = fromPast a (R.prefixTotals L 0 D) := by
  simpa only [zero_add] using R.walk_tail a f s D 0

theorem receipt_fst (R : Retail) (a : ℝ) (f : R.State L → R.Vec) (s : R.State L)
    (u : R.Vec) (D : ℕ → R.Vec) :
    (R.atReceipt a f s u D).1 =
      f (R.fixedWalk a f (R.beforeOrder a f s u) D ((L:ℕ)-1)) + D ((L:ℕ)-1) := by
  unfold atReceipt
  rw [R.walk_receipt_step]
  rfl

end OWMR.Retail
