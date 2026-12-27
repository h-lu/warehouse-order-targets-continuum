module

public import Solution.Equation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h c : ℝ} {V : R.State L → ℝ} {μ : Measure (R.Pair L)}
  {S K : ℝ → ℝ} {β m : ℕ → ℝ} {v : ℕ → R.State L → ℝ}

theorem DiscountLimit.recover (H : R.DiscountLimit h c V) (hh : h ∈ R.rates) :
    ∃ S K β m v, R.Vanishing h c V S K β m v := by
  obtain ⟨β,w,m,hβ,hb,ht,hw,hm,hg,hU⟩ := H
  choose u v F _ hd _ using fun n => R.discount_proof L h hh _ (hb n)
  have he (n) : EqOn (v n) (w n) {s | R.Reduced s} := by
    intro s hs
    exact (ENNReal.ofReal_eq_ofReal_iff ((hd n).nonneg hs) (hw n s hs).1).mp
      (((hd n).2.2.2.2.2.1 _ hs).2.2.1.symm.trans (hw n _ hs).2)
  have hu (n) : u n = m n := by
    apply (hd n).2.2.2.1.unique
    rw [(he n).image_eq]
    exact hm n
  have hv (n) : R.DiscountFacts h (β n) (m n) (v n) := by rw [← hu]; exact hd n
  obtain ⟨_,_,S,K,_,_,_,hs⟩ := R.span_proof L {h} (.inl ⟨_,hh,rfl⟩)
  refine ⟨S,K,β,m,v,hβ,hb,ht,hv,fun n => (hs _ rfl _ (hb n) _ _ (hv n)).2.1,hg,?_⟩
  intro B ε hε
  filter_upwards [hU B ε hε] with n hn s hs' hB
  rw [he n hs']
  exact hn s hs' hB

theorem Vanishing.gap_limit (H : R.Vanishing h c V S K β m v)
    {s : R.State L} {a : R.Action} (hs : R.Reduced s) (ha : R.Allowed s a) :
    Tendsto (fun n => R.dp h (β n) (v n) s a - v n s)
      atTop (𝓝 (R.objective h V s a - (c+V s))) := by
  have h := H.limit_dp (j := id) tendsto_id (q := (s,a)) ⟨hs,ha⟩
    (x := fun _ => (s,a)) (fun _ => ⟨hs,ha⟩) tendsto_const_nhds
  simpa only [id_eq,sub_sub_sub_cancel_right] using h.sub (H.lhs hs)

theorem Vanishing.law_le (H : R.Vanishing h c V S K β m v) (hh : h ∈ R.rates)
    (hu : R.FiniteLaw μ) : c ≤ (R.lawCost h μ).toReal := by
  refine le_of_tendsto H.gain (Eventually.of_forall fun n => ?_)
  obtain ⟨_,_,hn,_,he⟩ := (R.slack_proof L h hh μ hu).2 _ (H.discount n) _ _ (H.facts n)
  exact sub_nonneg.mp ((integral_nonneg_of_ae hn).trans he)

theorem vanishing_integral {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f : ℕ → X → ℝ} (hi : ∀ n, Integrable (f n) ν)
    (hn : ∀ n, ∀ᵐ x ∂ν, 0 ≤ f n x)
    (ht : Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 0)) :
    ∀ᵐ x ∂ν, ∀ a, Tendsto (fun n => f n x) atTop (𝓝 a) → a ≤ 0 := by
  let F := fun n x => ENNReal.ofReal (f n x)
  have hm (n) : AEMeasurable (F n) ν := (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h0 : Tendsto (fun n => ∫⁻ x, F n x ∂ν) atTop (𝓝 0) := by
    simpa only [F,← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _),ENNReal.ofReal_zero]
      using ENNReal.tendsto_ofReal ht
  have he := (lintegral_liminf_le' (u := atTop) hm).trans_eq h0.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).mp
    (le_antisymm he bot_le)] with x hx a ha
  exact ENNReal.ofReal_eq_zero.mp ((ENNReal.tendsto_ofReal ha).liminf_eq.symm.trans hx)

end OWMR.Retail
