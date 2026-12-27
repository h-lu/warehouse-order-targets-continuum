module

public import Solution.RoundOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {x y : R.Pair L}
  {u v : R.Out} {p e ρ : ℝ}

def pack (x : ℝ) (v : R.Vec) : R.Out := Fin.cons (α := fun _ => ℝ) x v

@[simp] theorem pack_zero (x : ℝ) (v : R.Vec) : R.pack x v 0 = x := rfl
@[simp] theorem pack_succ (x : ℝ) (v : R.Vec) (i : Fin R.n) : R.pack x v i.succ = v i := by
  simp [pack]
@[simp] theorem ships_at (u : R.Out) (i : Fin R.n) : R.ships u i = u i.succ := rfl

@[simp] theorem ships_pack (x : ℝ) (v : R.Vec) : R.ships (R.pack x v) = v := by
  ext i; simp

theorem out_ext {u v : R.Out} (h : u 0 = v 0) (ht : R.ships u = R.ships v) : u = v := by
  funext i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact congrFun ht j

theorem sum_out (u : R.Out) : (∑ i, u i) = u 0 + ∑ i, R.ships u i :=
  Fin.sum_univ_succ _

theorem out_0 (x : R.Pair L) : R.out x 0 = (∑ i, x.2.1 i) - R.front x.1 := rfl

theorem out_succ (x : R.Pair L) (i : Fin R.n) :
    R.out x i.succ = x.1.1 i - x.2.1 i := by simp [out]

theorem ships_out (x : R.Pair L) : R.ships (R.out x) = x.1.1 - x.2.1 := by
  ext i; exact R.out_succ _ _

theorem out_sum (x : R.Pair L) : (∑ i, R.out x i) = R.onHand x.1 := by
  rw [R.sum_out,R.out_0,R.ships_out,onHand]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  ring

theorem onHand_nonneg (hs : R.PhysicalState s) : 0 ≤ R.onHand s := sub_nonneg.mpr hs.1

theorem out_nonneg (ha : R.Capped x.1 x.2) : 0 ≤ R.out x := by
  intro j
  cases j using Fin.cases with
  | zero => exact sub_nonneg.mpr ha.1.1
  | succ i => rw [R.out_succ]; exact sub_nonneg.mpr (ha.2 i)

theorem capped_out (hx : 0 ≤ R.out x) (hp : x.2.2 ≤ R.back x.1) : R.Capped x.1 x.2 := by
  refine ⟨⟨sub_nonneg.mp (hx 0),hp⟩,fun i => ?_⟩
  exact sub_nonneg.mp ((R.out_succ x i) ▸ (hx i.succ) : 0 ≤ x.1.1 i - x.2.1 i)

theorem out_action (s : R.State L) (u : R.Out) (p : ℝ) (hs : (∑ i, u i) = R.onHand s) :
    R.out (s,s.1 - R.ships u,p) = u := by
  apply R.out_ext
  · rw [R.sum_out,onHand] at hs
    simp only [R.out_0,Pi.sub_apply,Finset.sum_sub_distrib]
    linarith
  · rw [R.ships_out]; exact sub_sub_cancel _ _

theorem flows_capped (hu : 0 ≤ u) (hs : (∑ i, u i) = R.onHand s)
    (hp : p ≤ R.back s) : R.Capped s (s.1 - R.ships u,p) :=
  R.capped_out (x := (s,s.1 - R.ships u,p)) (by rw [R.out_action _ _ _ hs]; exact hu) hp

theorem residual_next (hs : R.PhysicalState s) (ha : R.Free s a) (D : R.Vec) :
    R.out (s,a) 0 ≤ R.onHand (R.nextState s a D) := by
  have hl : R.front (R.nextState s a D) ≤ R.front s + ∑ i, D i := by
    unfold front nextState
    dsimp only
    by_cases ht : 0 + 1 < (L:ℕ)
    · rw [dite_eq_left ht]
      exact add_le_add_left (hs.2 (Fin.zero_le _)) _
    · rw [dite_eq_right ht]
      exact add_le_add_left (ha.2.trans (hs.2 (Fin.zero_le _))) _
  simp only [R.out_0,onHand,show (R.nextState s a D).1 = a.1 + D from rfl,
    Pi.add_apply,Finset.sum_add_distrib]
  linarith

end OWMR.Retail
