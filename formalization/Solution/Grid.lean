module

public import Solution.GridDispatch

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

namespace GridRun
variable (G : R.GridRun h C J u v)
include G

theorem valid (k : ℕ) : R.PhysicalState (v k).1.1 ∧
    (R.onHand (u k).1.1 = 0 → R.onHand (v k).1.1 = 0) := by
  induction k with
  | zero =>
    rw [G.start]
    exact ⟨(G.reference.reduced _).1,id⟩
  | succ k ih =>
    have ha := G.actual_out ih.1 ih.2
    have hb : R.Capped (v k).1.1 (v k).1.2 := R.capped_out ha.nonneg (G.p_le k)
    refine ⟨by rw [G.right]; exact R.next_physical ih.1 hb.1 _,fun hz => ?_⟩
    have hl : R.out (u k).1 0 ≤ R.onHand (u (k+1)).1.1 := by
      rw [G.left]
      exact R.residual_next (G.reference.reduced k).1 (G.reference.allowed k).1.1 _
    have h₀ : R.out (u k).1 0 = 0 :=
      le_antisymm (hl.trans_eq hz) (R.out_nonneg (x := (u k).1) (G.reference.allowed k).1 0)
    have he := G.incoming (k+1)
    rw [G.arrived_zero _ hz,Nat.cast_succ,add_sub_cancel_right,add_sub_cancel_right,R.diff_at,R.pack_zero,
      ha.preserves _ h₀,h₀,hz] at he
    linarith

theorem split (k : ℕ) : R.GridDispatch (R.out (u k).1) (R.differences u v ((k:ℤ)-1))
    (R.out (v k).1) (R.onHand (v k).1.1) C.ρ (C.spacing J) :=
  G.actual_out (G.valid k).1 (G.valid k).2

theorem capped (k : ℕ) : R.Capped (v k).1.1 (v k).1.2 :=
  R.capped_out (G.split k).nonneg (G.p_le k)

theorem neg_eq (k : ℕ) :
    R.massNeg (R.flowBounds (R.out (u k).1) (R.differences u v ((k:ℤ)-1)) - R.out (v k).1) =
      R.negError u v k := by
  rw [G.flow,sub_sub_cancel]; rfl

theorem identities : R.GridIdentities C J u v := by
  intro k
  dsimp only
  refine ⟨G.err _,?_,G.orders k,G.p_mem k,G.q_zero k,(G.split k).preserves,(G.valid k).2,
    G.diff_sum k,G.ships k,G.incoming k,G.abs_total k,fun hx => ?_,fun hx => ?_⟩
  · rw [G.back,order,add_sub_cancel]
  · rw [← G.neg_eq]
    exact (G.split k).increase hx
  · rw [← G.neg_eq]
    exact (G.split k).decrease hx

end GridRun

theorem grid_proof (R : Retail) : R.gridGoal := by
  intro L h C H J hj
  refine ⟨H.grid_card hj,H.levels_card hj,Ready.low_point C hj,Ready.high_point C hj,
    H.spacing_pos hj,H.spacing_bound hj,H.reference_adapted,H.grid_adapted hj,fun s hs D hd => ?_⟩
  have G := H.grid_run hj hs hd
  exact ⟨⟨rfl,fun k => ⟨(G.valid k).1,G.capped k,G.right k⟩⟩,G.identities⟩

end OWMR.Retail
