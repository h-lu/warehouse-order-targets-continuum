module

public import Solution.Stitch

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

theorem Prepared.radius_pos (P : R.Prepared h C) : 0 < C.radius :=
  (add_pos (add_pos P.ppos (R.LA_pos L)) R.total_pos).trans P.large.radius

theorem Prepared.lip_nonneg (P : R.Prepared h C) : 0 ≤ C.K C.radius :=
  (P.eqn.2.2.2.1 _ P.radius_pos.le).2.1

namespace WordData
variable (W)

def compareAt (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (n j : ℕ)
    (D : ℕ → R.Vec) : ℝ :=
  R.discrepancy W.κ (C.jointWalk (W.successor s w (W.mesh n j))
    (W.successor s w (W.mesh n (j+1))) D) W.remaining

theorem cmp_nonneg (s : R.State L) (w) (n j : ℕ) (D) : 0 ≤ W.compareAt s w n j D :=
  (R.discrepancy_mem _ _ _).1

theorem cmp_int (H : R.Ready h C) (s : R.State L) (w) (n j : ℕ) :
    Integrable (W.compareAt s w n j) R.stream := H.disc_int _ _ _ _

end WordData

namespace Varying
variable (A : R.Varying W) (H : R.Ready h C)
include A H

theorem succ_mem (hs : s ∈ C.bandSet) (hw : w ∈ W.rect) (hx : x ∈ Icc W.α W.β) :
    W.successor s w x ∈ C.bandSet :=
  H.after_mem hs (A.sub (WordData.replace_mem hw hx)) W.cut_le

theorem succ_gap (hs : s ∈ C.bandSet) (hw : w ∈ W.rect) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, midGap (fun x => C.V (W.successor s w x))
      (W.mesh n j) (W.mesh n (j+1))) ≤ C.K C.radius * W.width n / 2 := by
  have hh {x : ℝ} (hx : x ∈ Icc W.α W.β) := A.succ_mem H hs hw hx
  refine A.gap_sum hn (fun x hx y hy => ?_) (fun x hx y hy => ?_)
  · rw [W.successor_mid,smul_add]
    refine (H.prep.convex.2 (hh hx).1.1 (hh hy).1.1 (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).trans ?_
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  · exact ((H.prep.eqn.2.2.2.1 _ H.prep.radius_pos.le).2.2.2 _ _ (hh hx).1.1 (hh hy).1.1
      (H.prep.norm (hh hx).1) (H.prep.norm (hh hy).1)).trans
      (mul_le_mul_of_nonneg_left (W.successor_dist _ _ _ _) H.prep.lip_nonneg)

theorem inc_bound (hs : s ∈ C.bandSet) (hw : W.extend w D ∈ W.rect)
    (hn : 1 ≤ n) (hj : j < n) :
    |W.increment n j (W.extend w D)|^2 ≤ C.span^2 * W.compareAt s w n j D := by
  have hend (l) (hl : l ≤ n) := A.finish
    (WordData.replace_mem hw (A.mesh_mem hn hl)) hs
  have he (l) (hl : l ≤ n) : W.κ ≤ C.q (C.walk (W.successor s w (W.mesh n l)) D W.remaining) ∧
      (C.f (C.walk (W.successor s w (W.mesh n l)) D W.remaining)).2 =
        W.node n l (W.extend w D) := by
    rw [← W.walk_end]
    exact hend l hl
  have hx := he _ hj.le
  have hy := he _ hj
  have hq : W.κ ≤ max (R.quantity (C.trajectory (W.successor s w (W.mesh n j)) D W.remaining).1)
      (R.quantity (C.trajectory (W.successor s w (W.mesh n (j+1))) D W.remaining).1) :=
    hx.1.trans (le_max_left _ _)
  unfold WordData.compareAt discrepancy Control.jointWalk
  simp only [Control.trajectory] at hq
  simp only [Control.trajectory,ite_eq_left hq,hx.2,hy.2]
  rw [WordData.increment,abs_sub_comm]
  exact C.untruncate (A.node_mem H hn hj.le hw) (A.node_mem H hn hj hw)

end Varying
end OWMR.Retail
