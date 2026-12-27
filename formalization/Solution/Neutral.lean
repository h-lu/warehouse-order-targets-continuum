module

public import Solution.Sides

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {h a c K B : ℝ} {V W F : R.State L → ℝ}
  {ν : Measure (R.State L)}

theorem FixedValue.pass_limit [IsProbabilityMeasure ν] (H : R.FixedValue h a c W)
    (hK : 0 ≤ K) (hk : R.UniformBound a K W)
    (he : ∀ᶠ ε in 𝓝 0, -(∫ D, R.missed B ε D ∂R.day) ≤
      ∫ x, R.variation a K W L ε x ∂ν)
    {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ 𝓝 0)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun ε => R.variation a K W L ε x) l (𝓝 (F x))) :
    Integrable F ν ∧ 0 ≤ ∫ x, F x ∂ν := by
  have hm ε : AEStronglyMeasurable (R.variation a K W L ε) ν :=
    (R.variation_meas H.cont _ _ _).aestronglyMeasurable
  have hi := aestronglyMeasurable_of_tendsto_ae l hm ht
  have hb ε x : ‖R.variation a K W L ε x‖ ≤ K := R.variation_bound hK hk _ _ _
  have ht' := tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    (Eventually.of_forall hm) (Eventually.of_forall fun ε => Eventually.of_forall (hb ε))
    (integrable_const _) ht
  exact ⟨Integrable.of_bound hi K (ht.mono fun x hx => le_of_tendsto hx.norm
    (Eventually.of_forall fun ε => hb ε x)),
    by simpa using le_of_tendsto_of_tendsto ((R.missed_zero B).neg.mono_left hl) ht' (he.filter_mono hl)⟩

theorem neutral_proof (R : Retail) : R.neutralGoal := by
  intro L h _ a ha c V W G _ H
  obtain ⟨hn,hc⟩ := H.maximum G ha
  refine ⟨hn,hc,fun s hs => ⟨fun _ => H.keeps G ha.2.le hs,fun hb Q HQ => ?_⟩⟩
  have := HQ.1.1.1
  obtain ⟨K,hK,hk⟩ := H.2.2.2.1
  have hx := HQ.room ha.2 hb
  obtain ⟨B,he⟩ := HQ.receipt H G ha hK hk hs hb
  obtain ⟨hi,hl⟩ := H.pass_limit hK hk he (nhdsWithin_le_nhds (s := Iio (0:ℝ)))
    (F := fun x => h - R.leftW h a W x) (hx.mono fun _ hx => H.left_limit hx K)
  obtain ⟨hj,hr⟩ := H.pass_limit hK hk he (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    (F := fun x => R.rightW h a W x - h) (hx.mono fun _ hx => H.right_limit hx K)
  have h₁ : Integrable (R.leftW h a W) (R.marginal Q L).fst := by
    simpa only [Pi.sub_def,sub_sub_cancel] using (integrable_const h).sub hi
  have h₂ : Integrable (R.rightW h a W) (R.marginal Q L).fst := by
    simpa only [Pi.add_def,sub_add_cancel] using hj.add (integrable_const h)
  rw [integral_sub (integrable_const _) h₁,integral_const,probReal_univ,one_smul] at hl
  rw [integral_sub h₂ (integrable_const _),integral_const,probReal_univ,one_smul] at hr
  exact ⟨h₁,h₂,hx.mono fun _ hx => H.w_diff hx,sub_nonneg.mp hl,sub_nonneg.mp hr⟩

end OWMR.Retail
