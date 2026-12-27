module

public import Solution.SignedFlows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

structure GridRun (R : Retail) {L : ℕ+} (h : ℝ) (C : R.Control L) (J : ℕ)
    (u v : R.Process L) : Prop extends R.Together u v where
  ready : R.Ready h C
  size : 2 ≤ J
  band : ∀ k, (u k).1.1 ∈ C.bandSet
  base : ∀ k, (u k).1.2 = C.f (u k).1.1
  actual : ∀ k, (v k).1.2 = C.gridAction J (u k).1.1 (v k).1.1

theorem Ready.grid_run (H : R.Ready h C) (hj : 2 ≤ J) (hs : s ∈ C.bandSet)
    (hd : R.InBox D) : R.GridRun h C J (C.trajectory s D) (C.rounded J s D) :=
  ⟨C.together _ _ _,H,hj,H.walk_in hs hd,fun _ => rfl,fun _ => rfl⟩

namespace GridRun
variable (G : R.GridRun h C J u v)
include G

theorem reference : R.ReducedRun (fun j => (u j).1) (fun j => (u j).2) :=
  ⟨fun k => (G.band k).1.1,fun k => (G.base k).symm ▸ G.ready.prep.feasible (G.band k).1.1,
    G.left⟩

theorem p_eq (k : ℕ) : (v k).1.2.2 = C.roundP J (u k).1.1 (v k).1.1 :=
  congrArg Prod.snd (G.actual k)

theorem err_zero {i : ℤ} (hi : i < 0) :
    R.orderError u v i ∈ Icc 0 (C.spacing J) := by
  rw [R.no_error _ _ hi]
  exact left_mem_Icc.mpr (G.ready.spacing_pos G.size).le

theorem err (k : ℕ) : R.orderError u v k ∈ Icc 0 (C.spacing J) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he : R.orderError u v ((k:ℤ)-1) ∈ Icc 0 (C.spacing J) := by
      cases k with
      | zero => exact G.err_zero (by omega)
      | succ k => rw [Nat.cast_succ,add_sub_cancel_right]; exact ih k (by omega)
    rw [R.error_at,G.p_eq,G.base]
    exact (G.ready.rounding G.size (G.band k) he (G.back k)).1

theorem err_all (i : ℤ) : R.orderError u v i ∈ Icc 0 (C.spacing J) := by
  rcases lt_or_ge i 0 with h|h
  · exact G.err_zero h
  exact Int.toNat_of_nonneg h ▸ G.err i.toNat

theorem p_le (k : ℕ) : (v k).1.2.2 ≤ R.back (v k).1.1 := by
  rw [G.p_eq]
  exact (G.ready.rounding G.size (G.band k) (G.err_all _) (G.back k)).2.1

theorem p_mem (k : ℕ) (ho : 0 < R.quantity (v k).1) : (v k).1.2.2 ∈ C.grid J := by
  unfold quantity order at ho
  rw [G.p_eq] at ho ⊢
  exact (G.ready.rounding G.size (G.band k) (G.err_all _) (G.back k)).2.2.1 (sub_pos.mp ho)

theorem q_zero (k : ℕ) (ho : R.quantity (u k).1 = 0) : R.quantity (v k).1 = 0 := by
  unfold quantity at ho ⊢
  rw [G.base] at ho
  rw [order,G.p_eq,sub_eq_zero,eq_comm]
  exact (G.ready.rounding G.size (G.band k) (G.err_all _) (G.back k)).2.2.2 ho

theorem arrived_zero (k : ℕ) (hz : R.onHand (u k).1.1 = 0) :
    R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)) = R.orderError u v ((k:ℤ)-((L:ℕ):ℤ)-1) := by
  rcases lt_or_ge k (L:ℕ) with hk|hk
  · rw [R.no_error _ _ (by omega),R.no_error _ _ (by omega)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have he := G.reference.received i
  have hq : R.quantity (u i).1 = 0 :=
    le_antisymm (by linarith [G.reference.res_nonneg (i+((L:ℕ)-1))]) (G.reference.q_nonneg i)
  rw [Nat.cast_add,add_sub_cancel_right]
  linarith [G.orders i,G.q_zero i hq]

end GridRun
end OWMR.Retail
