module

public import Solution.Midpoint

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}


theorem ClosedDensities.word_pdf (H : R.ClosedDensities) (n : ℕ) :
    ∃ f : (Fin n → R.Vec) → ℝ,
      R.words n = volume.withDensity (fun w => ENNReal.ofReal (f w)) ∧
      ContinuousOn f (R.wordBox n) ∧ ∀ w ∈ R.wordBox n, 0 < f w := by
  choose K p B using H.box_pdf
  let g := fun D : R.Vec => ∏ i, p i (D i)
  have hm (i) := (B i).meas
  have hg : R.day = volume.withDensity (fun D => ENNReal.ofReal (g D)) :=
    product_density _ (fun _ => volume) p hm (fun i => (B i).nn) (fun i => (B i).density)
  refine ⟨fun w => ∏ j, g (w j),product_density _ (fun _ => volume) (fun _ => g)
    (fun _ => by unfold g; fun_prop)
    (fun _ _ => Finset.prod_nonneg fun i _ => (B i).nn _) (fun _ => hg),?_,fun w hw =>
      Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (B i).pos _ (⟨(hw j).1 i,(hw j).2 i⟩)⟩
  refine continuousOn_finsetProd _ fun j _ => continuousOn_finsetProd _ fun i _ => ?_
  exact (B i).cont.comp' (by fun_prop) (fun _ hw => ⟨(hw j).1 i,(hw j).2 i⟩)

theorem Varying.density (A : R.Varying W) (H : R.ClosedDensities) :
    ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d • (volume.restrict W.rect) ≤
      (R.words (C.m+W.k)).restrict W.rect := by
  obtain ⟨f,he,hc,hp⟩ := H.word_pdf (C.m+W.k)
  have hk : IsCompact W.rect := isCompact_Icc
  obtain ⟨w,hw,hm⟩ := hk.exists_isMinOn ⟨W.left,le_rfl,A.sides.le⟩ (hc.mono A.sub)
  refine ⟨f w,hp _ (A.sub hw),?_⟩
  rw [he,restrict_withDensity W.rect_closed.measurableSet,← withDensity_const]
  exact withDensity_mono ((ae_restrict_mem W.rect_closed.measurableSet).mono fun _ hx =>
    ENNReal.ofReal_le_ofReal (hm hx))

theorem WordData.weighted (W : R.WordData C) {d : ℝ} (hd : 0 < d)
    (hμ : ENNReal.ofReal d • (volume.restrict W.rect) ≤ (R.words (C.m+W.k)).restrict W.rect)
    {f : (Fin (C.m+W.k) → R.Vec) → ℝ} (hc : ContinuousOn f W.rect)
    (hn : ∀ w ∈ W.rect, 0 ≤ f w) :
    d * (∫ w in W.rect, f w ∂volume) ≤ ∫ w in W.rect, f w ∂R.words (C.m+W.k) := by
  have hi : IntegrableOn f W.rect (R.words (C.m+W.k)) := hc.integrableOn_compact isCompact_Icc
  have he := integral_mono_measure hμ ((ae_restrict_mem W.rect_closed.measurableSet).mono hn) hi
  rwa [integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul] at he

end OWMR.Retail
