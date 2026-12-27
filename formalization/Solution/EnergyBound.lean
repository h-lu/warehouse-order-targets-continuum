module

public import Solution.MeshMean

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem pull_mean {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {g : Y → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm

theorem split_mean {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {η : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X × Y → Z} {g : Z → ℝ}
    (hf : MeasurePreserving f (μ.prod ν) η) (hg : Integrable g η) {K : ℝ}
    (h : ∀ x, (∫ y, g (f (x,y)) ∂ν) ≤ K) : (∫ z, g z ∂η) ≤ K := by
  have hi : Integrable (fun q => g (f q)) (μ.prod ν) := (hf.integrable_comp hg.aestronglyMeasurable).mpr hg
  rw [← pull_mean hf hg,integral_prod _ hi]
  exact mean_le hi.integral_prod_left (Eventually.of_forall h)

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {s : R.State L} {x y : ℝ} {n j : ℕ} {D : ℕ → R.Vec}

namespace Varying
variable (A : R.Varying W) (H : R.Ready h C)
include A H

theorem word_mean (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) (E : R.WalkEstimate C W.κ c) :
    (∫ w in W.rect, W.meshCost n w ∂R.words (C.m+W.k)) ≤ C.span^2 * C.K C.radius / (2*c) := by
  rw [← integral_indicator W.rect_closed.measurableSet]
  refine split_mean (R.stitch_law _ W.cut)
    ((integrable_indicator_iff W.rect_closed.measurableSet).mpr
      ((A.mesh_cont hn).integrableOn_compact isCompact_Icc)) ?_
  intro p
  by_cases hp : ∃ D, R.stitch (C.m+W.k) (p,D) ∈ W.rect
  · obtain ⟨D,hd⟩ := hp
    obtain ⟨s,hs,_⟩ := H.reset_state
    have ht := A.slice_mean H hs hd hn hc E
    simpa only [WordData.extend,W.prefix_stitch] using ht
  push Not at hp
  simp only [indicator_of_notMem (hp _),integral_zero]
  exact div_nonneg (mul_nonneg (sq_nonneg _) H.prep.lip_nonneg) (by positivity)

theorem energy_bound (hd : R.ClosedDensities) {d : ℝ} (hp : 0 < d)
    (hμ : ENNReal.ofReal d • (volume.restrict W.rect) ≤ (R.words (C.m+W.k)).restrict W.rect) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → W.energy n ∈ Icc 0 K := by
  obtain ⟨c,hc,E⟩ := H.estimate hd A.pos
  let B := C.span^2 * C.K C.radius / (2*c)
  have hb : 0 ≤ B := div_nonneg (mul_nonneg (sq_nonneg _) H.prep.lip_nonneg) (by positivity)
  have ht := sub_pos.mpr A.width_pos
  refine ⟨B/d/(W.β-W.α) + 1,by positivity,fun n hn => ?_⟩
  rw [W.energy_eq]
  refine ⟨div_nonneg (integral_nonneg (A.mesh_nonneg hn)) ht.le,
    le_trans ?_ (le_add_of_nonneg_right zero_le_one)⟩
  apply div_le_div_of_nonneg_right _ ht.le
  rw [le_div_iff₀ hp,mul_comm]
  exact (W.weighted hp hμ (A.mesh_cont hn) (fun w _ => A.mesh_nonneg hn w)).trans
    (A.word_mean H hn hc E)

end Varying
end OWMR.Retail
