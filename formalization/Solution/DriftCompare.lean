module

public import Solution.DriftMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {m : ℕ} {l a B : ℝ}

open scoped Classical

namespace GridRun
variable (G : R.GridRun h C J u v)
include G

theorem increase (k : ℕ) :
    R.negError u v k ≤ R.negError u v ((k:ℤ)-1) + C.spacing J := by
  rw [← G.neg_eq]
  by_cases hm : R.lowShip (R.out (u k).1) C.ρ
  · exact (G.split k).increase hm
  have hh : ∀ i, C.ρ ≤ R.ships (R.out (u k).1) i := fun i =>
    le_of_not_gt (fun h => hm ⟨i,h⟩)
  have hp := G.ready.rect.pos
  have hs := G.ready.spacing_pos G.size
  refine ((G.split k).decrease hh).2.trans (max_le ?_ ?_)
  · exact (sub_le_self _ hp.le).trans (le_add_of_nonneg_right hs.le)
  · exact add_nonneg (R.massNeg_nonneg _) hs.le

theorem neg_initial : R.negError u v 0 ≤ C.spacing J := by
  have he := G.increase 0
  simpa [negError] using he

theorem neg_step (k : ℕ) : R.negError u v ((k+1:ℕ):ℤ) ≤ R.negError u v k + C.spacing J := by
  have he := G.increase (k+1)
  rwa [Nat.cast_succ,add_sub_cancel_right] at he

theorem decrease (k : ℕ) (hd : (u k).2 ∈ C.U) :
    R.negError u v ((k+1:ℕ):ℤ) ≤ max (R.negError u v k - C.ρ) 0 := by
  have hm (i) : C.ρ ≤ R.ships (R.out (u (k+1)).1) i := by
    rw [R.ships_out,G.base (k+1),G.left,G.base k]
    exact (G.ready.shipment (G.band k) hd i).le
  have he := ((G.split (k+1)).decrease hm).2
  rw [G.neg_eq,Nat.cast_succ,add_sub_cancel_right] at he
  exact he

theorem drift_compare (hm : R.NegativeDrift C m) (hf : C.spacing J ≤ C.ρ / (m:ℝ)) (k : ℕ) :
    R.negError u v k ≤ C.spacing J * R.drift C m (fun j => (u j).2) k := by
  have hp := G.ready.spacing_pos G.size
  have ht := (le_div_iff₀ (Nat.cast_pos.mpr hm.1)).mp hf
  induction k with
  | zero => rw [Nat.cast_zero,drift,mul_one]; exact G.neg_initial
  | succ k ih =>
    rw [C.drift_next,mul_max_of_nonneg _ _ hp.le,mul_zero,jump]
    split
    · rename_i hd
      refine (G.decrease k hd).trans (max_le_max ?_ le_rfl)
      linarith
    · refine (G.neg_step k).trans (le_max_of_le_left ?_)
      linarith

theorem linear_growth (k : ℕ) : R.negError u v k ≤ ((k:ℝ)+1)*C.spacing J := by
  induction k with
  | zero => simpa using G.neg_initial
  | succ k ih =>
    refine (G.neg_step k).trans ?_
    rw [Nat.cast_succ]
    linarith

end GridRun
end OWMR.Retail
