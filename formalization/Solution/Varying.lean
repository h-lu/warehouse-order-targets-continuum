module

public import Solution.WordWitness

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

theorem WordData.rect_closed (W : R.WordData C) : IsClosed W.rect := isClosed_Icc

theorem WordData.event_meas (W : R.WordData C) (t : ℕ) : MeasurableSet (W.event t) :=
  W.rect_closed.measurableSet.preimage (by unfold window; fun_prop)

theorem WordData.replace_mem (hw : w ∈ W.rect) {x : ℝ} (hx : x ∈ Icc W.α W.β) :
    W.replace w x ∈ W.rect := entry_mem hw hx

@[fun_prop] theorem WordData.cont_replace (W : R.WordData C) (w : Fin (C.m+W.k) → R.Vec) :
    Continuous (W.replace w) := cont_entry _ _ _

namespace Varying
variable (A : R.Varying W)
include A

theorem kpos : 1 ≤ W.k := A.1
theorem pos : 0 < W.κ := A.2.1
theorem later : C.m ≤ W.date.val := A.2.2.1
theorem strict : W.a < W.b := A.2.2.2.1
theorem range : W.interval ⊆ Icc (-R.LA L) C.pbar := A.2.2.2.2.1
theorem sides : R.Sides W.left W.right := A.2.2.2.2.2.1
theorem sub : W.rect ⊆ R.wordBox (C.m+W.k) := A.sides.sub
theorem pref : ∀ j, j.val < C.m → ∀ i, C.lo i < W.left j i ∧ W.right j i < C.hi i :=
  A.2.2.2.2.2.2.1
theorem cont : ContinuousOn W.P W.rect := A.2.2.2.2.2.2.2.1
theorem mass : 0 < R.words (C.m+W.k) W.rect := A.2.2.2.2.2.2.2.2.1
theorem start (hw : w ∈ W.rect) :
    ∃ x ∈ C.bandSet, W.κ ≤ C.q x ∧ ∀ s ∈ C.bandSet, C.after s w C.m = x :=
  (A.2.2.2.2.2.2.2.2.2 _ hw).1
theorem finish (hw : w ∈ W.rect) {s : R.State L} (hs : s ∈ C.bandSet) :
    W.κ ≤ C.q (C.after s w (C.m+W.k)) ∧ (C.f (C.after s w (C.m+W.k))).2 = W.P w :=
  (A.2.2.2.2.2.2.2.2.2 _ hw).2.1 _ hs
theorem ends (hw : w ∈ W.rect) :
    min (W.P (W.replace w W.α)) (W.P (W.replace w W.β)) < W.a ∧
    W.b < max (W.P (W.replace w W.α)) (W.P (W.replace w W.β)) :=
  (A.2.2.2.2.2.2.2.2.2 _ hw).2.2
theorem width_pos : W.α < W.β := (A.sides W.date W.store).2.1

theorem image : W.interval ⊆ W.P '' W.rect := by
  have hw : W.left ∈ W.rect := ⟨le_rfl,A.sides.le⟩
  have hx := WordData.replace_mem hw (left_mem_Icc.mpr A.width_pos.le)
  have hy := WordData.replace_mem hw (right_mem_Icc.mpr A.width_pos.le)
  have hc : IsPreconnected W.rect := (convex_Icc _ _).isPreconnected
  have hu := (A.ends hw).1
  have hv := (A.ends hw).2
  rcases le_total (W.P (W.replace W.left W.α)) (W.P (W.replace W.left W.β)) with h|h
  · rw [min_eq_left h] at hu; rw [max_eq_right h] at hv
    exact (Icc_subset_Icc hu.le hv.le).trans (hc.intermediate_value hx hy A.cont)
  · rw [min_eq_right h] at hu; rw [max_eq_left h] at hv
    exact (Icc_subset_Icc hu.le hv.le).trans (hc.intermediate_value hy hx A.cont)

theorem open_image {O : Set ℝ} (ho : IsOpen O) (hw : w ∈ W.rect) (hx : W.P w ∈ O) :
    ∃ B, MeasurableSet B ∧ 0 < R.words (C.m+W.k) B ∧ B ⊆ W.rect ∧ MapsTo W.P B O := by
  obtain ⟨z,hz,_⟩ := A.sides.mid
  have hi : (interior W.rect).Nonempty := ⟨z,mem_interior_iff_mem_nhds.mpr hz⟩
  have hc : w ∈ closure (interior W.rect) := by
    unfold WordData.rect
    rw [(convex_Icc _ _ (𝕜 := ℝ)).closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hw
  have ht : W.P ⁻¹' O ∈ 𝓝[W.rect] w := (A.cont w hw) (ho.mem_nhds hx)
  obtain ⟨U,hu,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  obtain ⟨V,hv,hV,hw'⟩ := mem_nhds_iff.mp hu
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hc V (hV.mem_nhds hw')
  have hm : y ∈ (R.words (C.m+W.k)).support := by
    rw [R.words_support]; exact A.sub (interior_subset hy')
  exact ⟨V ∩ W.rect,hV.measurableSet.inter W.rect_closed.measurableSet,
    (Measure.mem_support_iff_forall _).mp hm _ (inter_mem (hV.mem_nhds hy)
      (mem_interior_iff_mem_nhds.mp hy')),inter_subset_right,
    fun _ h => hs ⟨hv h.1,h.2⟩⟩

end Varying
end OWMR.Retail
