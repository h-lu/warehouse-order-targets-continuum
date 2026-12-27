module

public import Solution.LineIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {s : R.State L} {x y : ℝ} {n j : ℕ} {D : ℕ → R.Vec}
  {p q r : ℝ} {f : ℝ → ℝ}

namespace Test
variable (T : R.Test C f)
include T

theorem int (hp : p ∈ Icc (-R.LA L) C.pbar) (hq : q ∈ Icc (-R.LA L) C.pbar) :
    IntervalIntegrable f volume p q :=
  (T.1.mono (uIcc_subset_Icc hp hq)).intervalIntegrable

theorem covers (A : R.Varying W)
    (hp : p ∈ Icc (-R.LA L) C.pbar) (hq : q ∈ Icc (-R.LA L) C.pbar)
    (hl : p < W.a) (hu : W.b < q) :
    (∫ x in W.interval, f x) ≤ ∫ x in p..q, f x := by
  rw [WordData.interval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le A.strict.le]
  refine intervalIntegral.integral_mono_interval hl.le A.strict.le hu.le ?_ (T.int hp hq)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact T.2 x ⟨hp.1.trans hx.1.le,hx.2.trans hq.2⟩

theorem straddle (A : R.Varying W)
    (hp : p ∈ Icc (-R.LA L) C.pbar) (hq : q ∈ Icc (-R.LA L) C.pbar)
    (hl : min p q < W.a) (hu : W.b < max p q) :
    (∫ x in W.interval, f x) ≤ |∫ x in p..q, f x| := by
  rcases le_total p q with he|he
  · rw [min_eq_left he] at hl; rw [max_eq_right he] at hu
    exact (T.covers A hp hq hl hu).trans (le_abs_self _)
  · rw [min_eq_right he] at hl; rw [max_eq_left he] at hu
    rw [intervalIntegral.integral_symm,abs_neg]
    exact (T.covers A hq hp hl hu).trans (le_abs_self _)

theorem int_nn (A : R.Varying W) : 0 ≤ ∫ x in W.interval, f x :=
  setIntegral_nonneg measurableSet_Icc (fun x hx => T.2 x (A.range hx))

theorem sum_le (A : R.Varying W) (H : R.Ready h C) (hn : 1 ≤ n) (hw : w ∈ W.rect) :
    (∫ x in W.interval, f x) ≤
      ∑ j ∈ Finset.range n, |∫ x in W.node n j w..W.node n (j+1) w, f x| := by
  refine le_trans ?_ (Finset.abs_sum_le_sum_abs
    (fun j => ∫ x in W.node n j w..W.node n (j+1) w, f x) (Finset.range n))
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j => W.node n j w)
    (fun j hj => T.int (A.node_mem H hn hj.le hw) (A.node_mem H hn hj hw))]
  refine T.straddle A (A.node_mem H hn (Nat.zero_le _) hw) (A.node_mem H hn le_rfl hw) ?_ ?_
  · simpa only [W.node_def,W.mesh_zero,W.mesh_end hn] using (A.ends hw).1
  · simpa only [W.node_def,W.mesh_zero,W.mesh_end hn] using (A.ends hw).2

end Test
end OWMR.Retail
