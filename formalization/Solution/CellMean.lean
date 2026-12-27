module

public import Solution.RangeIntegral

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
  {r K : ℝ} {f : ℝ → ℝ}

namespace Test
variable (T : R.Test C f) (A : R.Varying W) (H : R.Ready h C)
include T A H

theorem interp (hn : 1 ≤ n) : ContinuousOn (fun w => f (W.interpolate n w)) W.rect :=
  T.1.comp' (A.interp_cont hn) fun _ hw => A.interp_mem H hn hw

theorem line_cont (hn : 1 ≤ n) (hw : w ∈ W.rect) (hj : j < n) :
    ContinuousOn (fun x => f (W.interpolate n (W.replace w x))) (Icc (W.mesh n j) (W.mesh n (j+1))) :=
  (T.interp A H hn).comp' (W.cont_replace w).continuousOn fun _ hx =>
    WordData.replace_mem hw (Icc_subset_Icc (A.mesh_mem hn hj.le).1 (A.mesh_mem hn hj).2 hx)

theorem cell_mean (hn : 1 ≤ n) (hw : w ∈ W.rect) (hr : 0 ≤ r) (hj : j < n) :
    2*r*|∫ t in W.node n j w..W.node n (j+1) w, f t| ≤
      r^2*(|W.increment n j w|^2/W.width n) +
      ∫ x in W.mesh n j..W.mesh n (j+1), f (W.interpolate n (W.replace w x))^2 := by
  have hm : W.mesh n (j+1) - W.mesh n j = W.width n := by rw [W.mesh_succ]; ring
  have ht := line_young (p := W.node n j w) (q := W.node n (j+1) w) (f := f)
    ((A.mesh_mono hn) (Nat.lt_succ_self j)) (T.line_cont A H hn hw hj) hr
  rw [hm] at ht
  exact ht fun x hx => congrArg f (A.on_rep hn hj hx w)

theorem fiber (hn : 1 ≤ n) (hw : w ∈ W.rect) (hr : 0 ≤ r) :
    2*r*(∫ x in W.interval, f x) ≤ r^2*W.meshCost n w +
      ∫ x in Icc W.α W.β, f (W.interpolate n (W.replace w x))^2 := by
  have hl := mul_le_mul_of_nonneg_left (T.sum_le A H hn hw) (show 0 ≤ 2*r by positivity)
  rw [Finset.mul_sum] at hl
  have hu := hl.trans (Finset.sum_le_sum fun j hj => T.cell_mean A H hn hw hr
    (Finset.mem_range.mp hj))
  let g := fun x => f (W.interpolate n (W.replace w x)) ^ 2
  have hi (j) (hj : j < n) :
      IntervalIntegrable g volume (W.mesh n j) (W.mesh n (j+1)) :=
    ((T.line_cont A H hn hw hj).pow 2).intervalIntegrable_of_Icc
      ((A.mesh_mono hn).monotone (Nat.le_succ _))
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [W.mesh_zero,W.mesh_end hn,intervalIntegral.integral_of_le A.width_pos.le,
    ← integral_Icc_eq_integral_Ioc] at he
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hu
  rw [← he]
  exact hu

end Test
end OWMR.Retail
