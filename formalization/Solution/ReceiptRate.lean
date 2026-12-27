module

public import Solution.CapSlope

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a : ℝ} {μ : Measure (R.Pair L)}

theorem receipt_rate (L : ℕ) (a : ℝ) (hh : h ∈ Ioo 0 R.Hmin) :
    ContinuousAt (fun y => R.receipt L y a) h := by
  let f := fun q : ℝ × (Fin L → R.Vec) => R.G (R.U q.1 - max (a+R.X L q.2) 0) +
    q.1 * max (-(a+R.X L q.2)) 0
  have hf : ContinuousOn f (R.prices ×ˢ R.wordBox L) := by
    have hu : ContinuousOn (fun q : ℝ × (Fin L → R.Vec) => R.U q.1)
        (R.prices ×ˢ R.wordBox L) :=
      R.cont_U.comp' continuous_fst.continuousOn (fun _ hx => hx.1)
    unfold f
    exact (R.cont_G.comp_continuousOn (hu.sub (by fun_prop))).add (by fun_prop)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (R.wordBox_compact L)).exists_bound_of_continuousOn hf
  have hr : ∀ᶠ y in 𝓝 h, y ∈ R.rates := Ioc_mem_nhds hh.1 hh.2
  refine tendsto_integral_filter_of_dominated_convergence (F := fun y w =>
    R.m y (a + R.X L w)) (fun _ => C)
    (hr.mono fun _ hy => (R.integrable_m_X hy L a).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [hr] with y hy
    filter_upwards [R.words_ae L] with w hw
    rw [R.m_formula hy]
    exact hC (y,w) ⟨R.price_of_rate hy,hw⟩
  · filter_upwards with w
    rw [R.m_formula (show h ∈ R.rates from ⟨hh.1,hh.2.le⟩)]
    exact (((R.cont_G.tendsto _).comp ((R.U_at hh).tendsto.sub_const _)).add
      (tendsto_id.mul_const _)).congr' (hr.mono fun _ hy => (R.m_formula hy _).symm)

theorem constant_receipt (hh : h ∈ R.rates) (hu : R.Invariant μ)
    (hp : ∀ᵐ q ∂μ, q.2.2 = a) :
    ENNReal.ofReal (R.receipt L h a) ≤ R.lawCost h μ := by
  obtain ⟨Q,_,_,_,HQ,_⟩ := (R.stationary_proof _ _ hu).1
  have := HQ.1.1.1
  have he := R.receipt_expectation hh (R.lawful_free HQ.1) 0
  have h₁ : ∀ᵐ u ∂Q, (u 0).1.2.2 = a := by
    rw [← HQ.2.1 0] at hp
    exact ae_of_ae_map (measurable_pi_apply 0).fst.aemeasurable hp
  rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (R.receipt L h a))
    (h₁.mono fun _ hx => congrArg (fun p => ENNReal.ofReal (R.receipt L h p)) hx),
    lintegral_const,measure_univ,mul_one] at he
  rw [← HQ.2.1 (0+(L:ℕ)),R.marginal_cost,← he]
  exact lintegral_mono_ae (HQ.1.2.mono fun u hw =>
    ENNReal.ofReal_le_ofReal (R.m_le hh (hw _).2.1.1.1.1))

theorem min_gain (hh : h ∈ R.rates) (hu : R.Minimizes h μ) :
    ∃ g, R.Gain L h g ∧ R.lawCost h μ = ENNReal.ofReal g ∧ g ≤ R.receipt L h (R.edge L) := by
  obtain ⟨g,V,_,_,_,_,hf⟩ := R.value_proof.2 L {h} (.inl ⟨_,hh,rfl⟩)
  have H := (hf h rfl).2
  obtain ⟨ν,hv,he⟩ := H.2.2.2.2.1
  refine ⟨g h,H.1,le_antisymm ((hu.2 ν hv).trans_eq he) (H.2.2.2.2.2 μ hu.1).1,
    (ENNReal.ofReal_le_ofReal_iff (R.receipt_nonneg hh _ _)).mp ?_⟩
  rw [← H.1.2 _ (R.zero_valid L)]
  exact R.finite_bound hh (R.zero_valid L)

end OWMR.Retail
