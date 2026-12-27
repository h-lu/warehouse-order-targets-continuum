module

public import Solution.MeshCell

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

theorem WordData.rep_dist (W : R.WordData C) {w : Fin (C.m+W.k) → R.Vec} {δ : ℝ} (hd : 0 < δ)
    (hx : |x-W.scalar w| < δ) : dist (W.replace w x) w < δ := by
  refine (dist_pi_lt_iff hd).mpr fun k => (dist_pi_lt_iff hd).mpr fun i => ?_
  change dist (setEntry w W.date W.store x k i) _ < _
  rcases eq_or_ne (k,i) (W.date,W.store) with he|he
  · have he' := Prod.mk.inj he
    rw [he'.1,he'.2,entry_self,Real.dist_eq]
    exact hx
  · rw [entry_other _ he,dist_self]
    exact hd

namespace Varying
variable (A : R.Varying W)
include A

theorem interp_cont (hn : 1 ≤ n) : ContinuousOn (W.interpolate n) W.rect := by
  refine (A.node_cont hn (Nat.zero_le _)).add (continuousOn_finsetSum _ fun j hj =>
    (A.inc_cont hn (Finset.mem_range.mp hj)).mul ?_)
  fun_prop

theorem interp_convex (hn : 1 ≤ n) (hj : j < n)
    (hx : W.scalar w ∈ Icc (W.mesh n j) (W.mesh n (j+1)))
    {S : Set ℝ} (hs : Convex ℝ S) (hl : W.node n j w ∈ S) (hr : W.node n (j+1) w ∈ S) :
    W.interpolate n w ∈ S := by
  have hp := A.pos_mem hn hx
  have he := hs hl hr (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel _ _)
  rw [A.on_cell hn hj hx,WordData.cell,WordData.increment]
  simp only [smul_eq_mul] at he
  convert he using 1
  ring

theorem interp_mem (H : R.Ready h C) (hn : 1 ≤ n) (hw : w ∈ W.rect) :
    W.interpolate n w ∈ Icc (-R.LA L) C.pbar := by
  obtain ⟨j,hj,hx⟩ := W.locate hn (W.scalar_mem hw)
  exact A.interp_convex hn hj hx (convex_Icc _ _) (A.node_mem H hn hj.le hw)
    (A.node_mem H hn hj hw)

theorem uniform_interp (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w ∈ W.rect, |W.interpolate n w - W.P w| < ε := by
  have hk : IsCompact W.rect := isCompact_Icc
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous A.cont) ε he
  filter_upwards [eventually_ge_atTop 1,W.width_lim.eventually (gt_mem_nhds hd)] with n hn hδ w hw
  obtain ⟨j,hj,hx⟩ := W.locate hn (W.scalar_mem hw)
  have ha : ∀ k ≤ n, |W.mesh n k-W.scalar w| < δ →
      W.node n k w ∈ Ioo (W.P w-ε) (W.P w+ε) := by
    intro k hk hx'
    have ht := hu _ (WordData.replace_mem hw (A.mesh_mem hn hk)) _ hw (W.rep_dist (w := w) (x := W.mesh n k) hd hx')
    rw [Real.dist_eq,abs_lt] at ht
    rw [W.node_def]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  change W.width n < δ at hδ
  have he' := W.mesh_succ n j
  have hl := ha j hj.le (abs_lt.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  have hr := ha (j+1) hj (abs_lt.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  have ht := A.interp_convex hn hj hx (convex_Ioo _ _) hl hr
  exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩

end Varying

theorem energy_proof (R : Retail) : R.energyGoal := by
  intro hd L h C H W A
  obtain ⟨d,hp,hμ⟩ := A.density hd
  obtain ⟨K,hK,he⟩ := A.energy_bound H hd hp hμ
  exact ⟨K,d,hK,hp,hμ,he,A.uniform_interp⟩

end OWMR.Retail
