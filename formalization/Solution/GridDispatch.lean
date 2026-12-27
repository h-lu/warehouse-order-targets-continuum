module

public import Solution.GridOrders

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

def lowShip (R : Retail) (a : R.Out) (ρ : ℝ) := ∃ i, R.ships a i < ρ

structure GridDispatch (R : Retail) (a r g : R.Out) (p ρ δ : ℝ) : Prop extends R.FlowSplit a g p where
  increase : R.lowShip a ρ → R.massNeg (R.flowBounds a r - g) ≤ R.massNeg r + δ
  decrease : (∀ i, ρ ≤ R.ships a i) →
    R.massNeg (R.flowBounds a r - g) = (∑ i, max (-(R.ships a i + R.ships r i)) 0) ∧
    R.massNeg (R.flowBounds a r - g) ≤ max (R.massNeg r - ρ) 0

def Control.dispatch (C : R.Control L) (u v : R.Process L) (k : ℕ) : R.Out :=
  let a := R.out (u k).1
  let r := R.differences u v ((k:ℤ)-1)
  if ∃ i, R.ships a i < C.ρ then R.smallFlows a (R.onHand (u k).1.1 - R.onHand (v k).1.1)
  else R.largeFlows (R.flowBounds a r) (R.front (v k).1.1 - R.front (u k).1.1)

namespace GridRun
variable (G : R.GridRun h C J u v)
include G

theorem dispatch_eq (k : ℕ) : (v k).1.2.1 = (v k).1.1.1 - R.ships (C.dispatch u v k) := by
  have hh : ((u k).1.1,C.f (u k).1.1) = (u k).1 := by rw [← G.base]
  rw [G.actual]
  simp only [Control.gridAction,hh,G.retail]
  rfl

theorem dispatch_bounds (hp : R.PhysicalState (v k).1.1)
    (hz : R.onHand (u k).1.1 = 0 → R.onHand (v k).1.1 = 0) :
    R.GridDispatch (R.out (u k).1) (R.differences u v ((k:ℤ)-1))
      (C.dispatch u v k) (R.onHand (v k).1.1) C.ρ (C.spacing J) := by
  have hu : 0 ≤ R.out (u k).1 := R.out_nonneg (G.reference.allowed k).1
  have ht := R.onHand_nonneg hp
  have he := G.incoming k
  have hδ := (G.ready.spacing_pos G.size).le
  unfold Control.dispatch
  dsimp only
  split
  · rename_i hs
    have hl : R.differences u v ((k:ℤ)-1) 0 - C.spacing J ≤
        R.onHand (u k).1.1 - R.onHand (v k).1.1 := by
      linarith [ (G.err_all ((k:ℤ)-((L:ℕ):ℤ))).1, (G.err_all ((k:ℤ)-((L:ℕ):ℤ)-1)).2]
    obtain ⟨ha,hb⟩ := R.small_flow_error hu ht (by rw [R.out_sum]; exact hz)
      (by rw [R.out_sum]) hδ hl
    exact ⟨ha,fun _ => hb,fun h => by obtain ⟨i,hi⟩ := hs; exact (hi.not_ge (h i)).elim⟩
  rename_i hs
  have ha : ∀ i, C.ρ ≤ R.ships (R.out (u k).1) i := by push Not at hs; exact hs
  have hb : 0 ≤ R.front (v k).1.1 - R.front (u k).1.1 := by
    rw [G.front]; exact (G.err_all _).1
  have hc := R.large_flow_error hu G.ready.rect.pos ha ht hb (G.bounds_sum k)
  exact ⟨hc.1,fun h => (hs h).elim,fun _ => hc.2⟩

theorem actual_out (hp : R.PhysicalState (v k).1.1)
    (hz : R.onHand (u k).1.1 = 0 → R.onHand (v k).1.1 = 0) :
    R.GridDispatch (R.out (u k).1) (R.differences u v ((k:ℤ)-1))
      (R.out (v k).1) (R.onHand (v k).1.1) C.ρ (C.spacing J) := by
  have hb := G.dispatch_bounds hp hz
  have hx : (v k).1 = ((v k).1.1,(v k).1.1.1 - R.ships (C.dispatch u v k),(v k).1.2.2) :=
    Prod.ext rfl (Prod.ext (G.dispatch_eq k) rfl)
  have he := R.out_action _ _ (v k).1.2.2 hb.sum
  rw [← hx] at he
  rwa [he]

end GridRun
end OWMR.Retail
