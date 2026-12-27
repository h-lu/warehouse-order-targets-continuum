module

public import Solution.MidResidual

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

structure DeferBounds (R : Retail) {L : ℕ+} (h κ γ c B : ℝ) (C : R.Control L) : Prop where
  pos : 0 < γ
  small : γ ≤ min (1/4) (κ/2)
  cpos : 0 < c
  Bpos : 0 < B
  scale : B * γ * (4 * (R.n : ℝ)) ≤ c
  charges : ∀ i, R.P i + h ≤ B
  gap : ∀ s ∈ C.bandSet, ∀ i, ∀ z : ℝ, let y := R.u i h - (C.f s).1 i
    c * trunc (y-z)^2 ≤ midGap (R.Gi i) y z

theorem Ready.defer_bounds (H : R.Ready h C) (hd : R.ClosedDensities) (hk : 0 < κ) :
    ∃ γ c B, R.DeferBounds h κ γ c B C := by
  let B := (∑ i, R.P i) + h
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ =>
    (R.positive i).2.2.le) H.prep.rate.1
  have hn : (0:ℝ) < R.n := Nat.cast_pos.mpr (by have := R.two; omega)
  obtain ⟨c,hc,he⟩ := (R.curvature_proof hd).2.2 _ _ _ H
  let γ := min (min (1/4) (κ/2)) (c/(B * (4 * (R.n:ℝ))))
  have hp : 0 < γ := by unfold γ; positivity
  refine ⟨γ,c,B,hp,min_le_left _ _,hc,hB,?_,fun i => ?_,he⟩
  · rw [mul_comm B, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · exact add_le_add_left (Finset.single_le_sum (f := R.P) (fun j _ =>
      (R.positive j).2.2.le) (Finset.mem_univ i)) _

namespace DeferBounds
variable {c B : ℝ} (G : R.DeferBounds h κ γ c B C)
include G

theorem split_gap (s : R.State L) (hs : s ∈ C.bandSet) (i : Fin R.n) (v : ℝ) :
    let w := (C.f s).1 i
    R.phi h i ((w+v)/2) + c * trunc (w-v)^2 ≤ (R.phi h i w + R.phi h i v)/2 := by
  intro w
  have hh := G.gap s hs i (R.u i h - v)
  dsimp only at hh
  change c * trunc (R.u i h - w - (R.u i h - v))^2 ≤
    midGap (R.Gi i) (R.u i h - w) (R.u i h - v) at hh
  unfold midGap at hh
  rw [show R.u i h - w - (R.u i h - v) = -(w-v) by ring,trunc_neg,
    show (R.u i h - w + (R.u i h - v))/2 = R.u i h - (w+v)/2 by ring] at hh
  unfold phi
  linarith

theorem mid_charge (j : ℕ) (hs : (u j).1.1.1 ∈ C.bandSet) (he : (u j).1.1.2 = C.f (u j).1.1.1) :
    R.cost h (R.midPair u j).1 (R.midPair u j).2 + c * (∑ i, trunc (R.splitError u j i)^2) ≤
      (R.cost h (u j).1.1.1 (u j).1.1.2 + R.cost h (u j).1.2.1 (u j).1.2.2)/2 := by
  have hh (i) : R.phi h i ((R.midPair u j).2.1 i) + c * trunc (R.splitError u j i)^2 ≤
      (R.phi h i ((u j).1.1.2.1 i) + R.phi h i ((u j).1.2.2.1 i))/2 := by
    rw [R.mid_split,splitError,Pi.sub_apply,he]
    exact G.split_gap _ hs _ _
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib] at hl
  unfold cost allocationCost
  rw [R.mid_front]
  linarith

end DeferBounds
end OWMR.Retail
