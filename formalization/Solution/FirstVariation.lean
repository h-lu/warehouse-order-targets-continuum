module

public import Solution.InitialError

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {h a c K B ε : ℝ} {V W : R.State L → ℝ}
  {v : R.Vec} {Q : Measure (R.Process L)}

theorem FixedValue.start_le (H : R.FixedValue h a c W) (G : R.Constructed h c V)
    (ha : a ∈ Ioo (-R.LA L) 0) (hK : 0 ≤ K) (hk : R.UniformBound a K W)
    (hB : 0 ≤ B) (hl : R.LocalSlope B V) (hs : s ∈ R.maximalGap a V W)
    (hv : R.FixedMin h a c W s v) (hp : a+ε ≤ R.back s) (hu : a+ε ≤ 0) (he : |ε| ≤ 1) :
    -(∫ D, R.missed (B+K) ε D ∂R.day) ≤
      ∫ D, R.variation a K W 1 ε (R.nextState s (v,a) D) ∂R.day := by
  obtain ⟨ho,hm⟩ := H.keeps G ha.2.le hs hv
  obtain ⟨hi,h₁⟩ := G.2.1.1 _ hs.1.1 _ (hv.1.change_p hp)
  have h₂ := ho.2
  have hj := (G.2.1.1 _ hs.1.1 _ ho.1).1
  have h₃ : 0 ≤ ∫ D, (V (R.nextState s (v,a+ε) D) - V (R.nextState s (v,a) D)) / |ε| ∂R.day := by
    rw [integral_div,integral_sub hi hj]
    apply div_nonneg _ (abs_nonneg _)
    simp only [objective,cost] at h₁ h₂
    linarith
  have hv' : Integrable (fun D => R.variation a K W 1 ε (R.nextState s (v,a) D)) R.day :=
    R.variation_int (R.cont_nextState.measurable.comp
      ((measurable_const (a := (s,v,a))).prodMk measurable_id)) H.cont hK hk _ _
  have hm' := R.missed_int (B+K) ε
  rw [neg_le_iff_add_nonneg,← integral_add hv' hm']
  exact h₃.trans (integral_mono_ae ((hi.sub hj).div_const _) (hv'.add hm')
    (R.day_ae.mono fun D hd => R.variation_first ha hK hk hB hl hs.1 hv.1
      (H.cap hs.1 hv) hp hu he hd (hm _ hd)))

theorem Lawful.integral_step (H : R.Lawful Q) {F : R.State L → ℝ} (t : ℕ)
    (hi : Integrable F (R.marginal Q (t+1)).fst) :
    Integrable (fun q => ∫ D, F (R.nextState q.1 q.2 D) ∂R.day) (R.marginal Q t) ∧
    (∫ q, ∫ D, F (R.nextState q.1 q.2 D) ∂R.day ∂R.marginal Q t) =
      ∫ s, F s ∂(R.marginal Q (t+1)).fst := by
  have := H.1.1
  rw [← R.next_law (R.lawful_free H) t] at hi
  have hj := hi.comp_measurable R.cont_nextState.measurable
  refine ⟨hj.integral_prod_left,?_⟩
  rw [← R.next_law (R.lawful_free H) t,
    integral_map R.cont_nextState.measurable.aemeasurable hi.aestronglyMeasurable]
  exact (integral_prod _ hj).symm

theorem marginal_ineq {F G : R.Pair L → ℝ} {t : ℕ}
    (hi : Integrable F (R.marginal Q t)) (hj : Integrable G (R.marginal Q t))
    (he : ∀ᵐ u ∂Q, F (u t).1 ≤ G (u t).1) :
    (∫ q, F q ∂R.marginal Q t) ≤ ∫ q, G q ∂R.marginal Q t := by
  have hm : Measurable (fun u : R.Process L => (u t).1) := (measurable_pi_apply t).fst
  rw [marginal,integral_map hm.aemeasurable hi.aestronglyMeasurable,
    integral_map hm.aemeasurable hj.aestronglyMeasurable]
  exact integral_mono_ae (hi.comp_measurable hm) (hj.comp_measurable hm) he

end OWMR.Retail
