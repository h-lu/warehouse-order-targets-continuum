module

public import Solution.WalkEstimate

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {n j : ℕ}

namespace WordData

def mesh (W : R.WordData C) (n j : ℕ) : ℝ := W.α + (j:ℝ) * W.width n

@[simp] theorem mesh_zero (W : R.WordData C) (n : ℕ) : W.mesh n 0 = W.α := by simp [mesh]

theorem mesh_end (W : R.WordData C) (hn : 1 ≤ n) : W.mesh n n = W.β := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  unfold mesh width
  field_simp
  ring

theorem mesh_succ (W : R.WordData C) (n j : ℕ) : W.mesh n (j+1) = W.mesh n j + W.width n := by
  unfold mesh
  push_cast
  ring

theorem node_def (W : R.WordData C) (n j : ℕ) (w) :
    W.node n j w = W.P (W.replace w (W.mesh n j)) := rfl

def increment (W : R.WordData C) (n j : ℕ) (w : Fin (C.m+W.k) → R.Vec) :=
  W.node n (j+1) w - W.node n j w

def meshCost (W : R.WordData C) (n : ℕ) (w : Fin (C.m+W.k) → R.Vec) :=
  ∑ j ∈ Finset.range n, |W.increment n j w|^2 / W.width n

theorem energy_eq (W : R.WordData C) (n : ℕ) :
    W.energy n = (∫ w in W.rect, W.meshCost n w ∂volume) / (W.β - W.α) := rfl

theorem rep_cont (W : R.WordData C) (x : ℝ) :
    Continuous (fun w => W.replace w x) := by
  unfold replace
  apply continuous_pi
  intro j
  by_cases hj : j = W.date
  · subst j
    simp only [Function.update_self]
    apply continuous_pi
    intro i
    by_cases hi : i = W.store <;> simp [hi] <;> fun_prop
  · simp only [Function.update_of_ne hj]
    fun_prop

end WordData

namespace Varying
variable (A : R.Varying W)
include A

theorem mesh_pos (hn : 1 ≤ n) : 0 < W.width n :=
  div_pos (sub_pos.mpr A.width_pos) (Nat.cast_pos.mpr hn)

theorem mesh_mono (hn : 1 ≤ n) : StrictMono (W.mesh n) := by
  intro i j he
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr he) (A.mesh_pos hn)) _

theorem mesh_mem (hn : 1 ≤ n) (hj : j ≤ n) : W.mesh n j ∈ Icc W.α W.β := by
  simpa only [W.mesh_zero,W.mesh_end hn] using
    (show W.mesh n j ∈ Icc (W.mesh n 0) (W.mesh n n) from
      ⟨(A.mesh_mono hn).monotone (Nat.zero_le _),(A.mesh_mono hn).monotone hj⟩)

theorem p_mem (H : R.Ready h C) (hw : w ∈ W.rect) : W.P w ∈ Icc (-R.LA L) C.pbar := by
  obtain ⟨s,hs,_⟩ := H.reset_state
  rw [← (A.finish hw hs).2]
  exact H.p_range (H.after_mem hs (A.sub hw) le_rfl)

theorem node_mem (H : R.Ready h C) (hn : 1 ≤ n) (hj : j ≤ n) (hw : w ∈ W.rect) :
    W.node n j w ∈ Icc (-R.LA L) C.pbar :=
  A.p_mem H (WordData.replace_mem hw (A.mesh_mem hn hj))

theorem node_cont (hn : 1 ≤ n) (hj : j ≤ n) : ContinuousOn (W.node n j) W.rect :=
  A.cont.comp' (W.rep_cont _).continuousOn fun _ hw =>
    WordData.replace_mem hw (A.mesh_mem hn hj)

theorem inc_cont (hn : 1 ≤ n) (hj : j < n) : ContinuousOn (W.increment n j) W.rect :=
  (A.node_cont hn hj).sub (A.node_cont hn hj.le)

theorem mesh_cont (hn : 1 ≤ n) : ContinuousOn (W.meshCost n) W.rect :=
  continuousOn_finsetSum _ fun _ hj =>
    (((A.inc_cont hn (Finset.mem_range.mp hj)).abs).pow 2).div_const _

theorem mesh_nonneg (hn : 1 ≤ n) (w) : 0 ≤ W.meshCost n w :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (A.mesh_pos hn).le

end Varying
end OWMR.Retail
