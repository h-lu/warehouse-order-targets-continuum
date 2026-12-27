module

public import Solution.Increment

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
  {c : ℝ}

namespace Varying
variable (A : R.Varying W) (H : R.Ready h C)
include A H

theorem cmp_mean (hs : s ∈ C.bandSet) (hw : w ∈ W.rect) (hn : 1 ≤ n)
    (E : R.WalkEstimate C W.κ c) :
    c * (∫ D, ∑ j ∈ Finset.range n, W.compareAt s w n j D ∂R.stream) ≤
      C.K C.radius * W.width n / 2 := by
  rw [integral_finsetSum _ (fun j _ => W.cmp_int H _ _ _ j),Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (A.succ_gap H hs hw hn)
  have ht := Finset.mem_range.mp hj
  simp only [midGap]
  rw [W.successor_mid]
  exact E _ (A.succ_mem H hs hw (A.mesh_mem hn ht.le))
    _ (A.succ_mem H hs hw (A.mesh_mem hn ht)) W.remaining

theorem mesh_le (hs : s ∈ C.bandSet) (hn : 1 ≤ n) (w) (D) :
    W.rect.indicator (W.meshCost n) (W.extend w D) ≤
      C.span^2 * (∑ j ∈ Finset.range n, W.compareAt s w n j D) / W.width n := by
  have hp := A.mesh_pos hn
  by_cases hw : W.extend w D ∈ W.rect
  · rw [indicator_of_mem hw,WordData.meshCost,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_le_sum fun j hj =>
      div_le_div_of_nonneg_right (A.inc_bound H hs hw hn (Finset.mem_range.mp hj)) hp.le
  rw [indicator_of_notMem hw]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ =>
    W.cmp_nonneg _ _ _ j _)) hp.le

omit H in
theorem indicator_int {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → (Fin (C.m+W.k) → R.Vec)} (hg : Measurable g) (hn : 1 ≤ n) :
    Integrable (fun v => W.rect.indicator (W.meshCost n) (g v)) μ := by
  have hi : Integrable (W.rect.indicator (W.meshCost n)) (μ.map g) :=
    (integrable_indicator_iff W.rect_closed.measurableSet).mpr
      ((A.mesh_cont hn).integrableOn_compact isCompact_Icc)
  exact hi.comp_measurable hg

theorem slice_mean (hs : s ∈ C.bandSet) (hw : w ∈ W.rect) (hn : 1 ≤ n)
    (hc : 0 < c) (E : R.WalkEstimate C W.κ c) :
    (∫ D, W.rect.indicator (W.meshCost n) (W.extend w D) ∂R.stream) ≤
      C.span^2 * C.K C.radius / (2*c) := by
  have hp := A.mesh_pos hn
  have hi := A.indicator_int (μ := R.stream) (g := W.extend w)
    ((R.measurable_stitch _ _).comp (measurable_const.prodMk measurable_id)) hn
  have hj : Integrable (fun D => ∑ j ∈ Finset.range n, W.compareAt s w n j D) R.stream :=
    integrable_finsetSum _ fun _ _ => W.cmp_int H _ _ _ _
  refine (integral_mono hi ((hj.const_mul (C.span^2)).div_const (W.width n))
    (A.mesh_le H hs hn w)).trans ?_
  rw [integral_div,integral_const_mul,div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (A.cmp_mean H hs hw hn E) (sq_nonneg C.span)]

end Varying
end OWMR.Retail
