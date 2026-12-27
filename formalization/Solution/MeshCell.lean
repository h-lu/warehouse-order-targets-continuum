module

public import Solution.EnergyBound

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

theorem finite_cover {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : x ∈ Icc (a 0) (a n)) : ∃ j < n, x ∈ Icc (a j) (a (j+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (a n) x with h|h
    · exact ⟨n,Nat.lt_succ_self _,h,hx.2⟩
    by_cases hn : n = 0
    · subst n; exact ⟨0,Nat.zero_lt_one,hx⟩
    obtain ⟨j,hj,hx⟩ := ih (by omega) ⟨hx.1,h⟩
    exact ⟨j,by omega,hx⟩

namespace WordData
variable (W)

def position (n j : ℕ) (x : ℝ) := (x-W.mesh n j) / W.width n

def cell (n j : ℕ) (w : Fin (C.m+W.k) → R.Vec) (x : ℝ) :=
  W.node n j w + W.increment n j w * W.position n j x

def scalar (w : Fin (C.m+W.k) → R.Vec) := w W.date W.store

theorem scalar_mem (hw : w ∈ W.rect) : W.scalar w ∈ Icc W.α W.β :=
  ⟨hw.1 _ _,hw.2 _ _⟩

@[simp] theorem scalar_replace (w) (x : ℝ) : W.scalar (W.replace w x) = x := by
  simp [scalar,replace]

@[simp] theorem replace_scalar (w) : W.replace w (W.scalar w) = w := by
  simp [scalar,replace]

@[simp] theorem rep_rep (w) (x y : ℝ) : W.replace (W.replace w x) y = W.replace w y := by
  simp [replace]

@[simp] theorem node_rep (n j) (w) (x : ℝ) : W.node n j (W.replace w x) = W.node n j w := by
  simp [node]

@[simp] theorem cell_rep (n j) (w) (x y : ℝ) :
    W.cell n j (W.replace w x) y = W.cell n j w y := by simp [cell,increment]

theorem interpolate_eq (n : ℕ) (w) :
    W.interpolate n w = W.node n 0 w + ∑ j ∈ Finset.range n, W.increment n j w *
      min 1 (max 0 (W.position n j (W.scalar w))) := by
  simp only [interpolate,position,mesh,increment,scalar,sub_add_eq_sub_sub]

theorem width_lim : Tendsto W.width atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem locate (hn : 1 ≤ n) (hx : x ∈ Icc W.α W.β) :
    ∃ j < n, x ∈ Icc (W.mesh n j) (W.mesh n (j+1)) :=
  finite_cover hn (by simpa only [W.mesh_zero,W.mesh_end hn] using hx)

end WordData

namespace Varying
variable (A : R.Varying W)
include A

theorem pos_mem (hn : 1 ≤ n) (hx : x ∈ Icc (W.mesh n j) (W.mesh n (j+1))) :
    W.position n j x ∈ Icc 0 1 := by
  have hp := A.mesh_pos hn
  refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  linarith [hx.2,W.mesh_succ n j]

theorem on_cell (hn : 1 ≤ n) (hj : j < n)
    (hx : W.scalar w ∈ Icc (W.mesh n j) (W.mesh n (j+1))) :
    W.interpolate n w = W.cell n j w (W.scalar w) := by
  have hm := (A.mesh_mono hn).monotone
  have hp := A.mesh_pos hn
  have hq := A.pos_mem hn hx
  let f := fun k => W.increment n k w * min 1 (max 0 (W.position n k (W.scalar w)))
  have ha : ∑ k ∈ Finset.range j, f k = W.node n j w - W.node n 0 w := by
    rw [← Finset.sum_range_sub (fun k => W.node n k w)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have ht := (hm (show k+1 ≤ j from Finset.mem_range.mp hk)).trans hx.1
    have he : 1 ≤ W.position n k (W.scalar w) :=
      (le_div_iff₀ hp).mpr (by linarith [W.mesh_succ n k])
    rw [show f k = W.increment n k w from by
      unfold f; rw [min_eq_left (he.trans (le_max_right _ _)),mul_one]]
    rfl
  have hb : ∑ k ∈ Finset.Ico (j+1) n, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have ht := hx.2.trans (hm (Finset.mem_Ico.mp hk).1)
    have he : W.position n k (W.scalar w) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hp.le
    unfold f
    rw [max_eq_left he,min_eq_right zero_le_one,mul_zero]
  rw [W.interpolate_eq,← Finset.sum_range_add_sum_Ico f hj,hb,add_zero,
    Finset.sum_range_succ,ha]
  unfold f WordData.cell
  rw [max_eq_right hq.1,min_eq_right hq.2]
  ring

theorem on_rep (hn : 1 ≤ n) (hj : j < n)
    (hx : x ∈ Icc (W.mesh n j) (W.mesh n (j+1))) (w) :
    W.interpolate n (W.replace w x) = W.cell n j w x := by
  rw [A.on_cell hn hj (by simpa only [W.scalar_replace] using hx),W.scalar_replace,W.cell_rep]

end Varying
end OWMR.Retail
