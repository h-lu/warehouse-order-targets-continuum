module

public import Solution.Trim

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped BoundedContinuousFunction

variable (R : Retail) {L : ℕ+} {h : ℝ} {H : ℕ → ℕ} {Q : ℕ → Measure (R.Process L)}
  {μ : Measure (R.Pair L)}

theorem invariant_by_tests (μ : Measure (R.Pair L)) [IsProbabilityMeasure μ]
    (hg : ∀ᵐ q ∂μ, q ∈ R.graph L)
    (hc : ∀ f : R.State L →ᵇ ℝ, (∫ q, R.changeTest f q ∂μ) = 0) :
    R.Invariant μ := by
  refine ⟨inferInstance,hg,probability_ext fun f => ?_⟩
  exact sub_eq_zero.mp ((R.change_mean μ f).symm.trans (hc f))

theorem occ_invariant (hH : Tendsto H atTop atTop) (hQ : ∀ k, R.CappedLaw (Q k))
    (hw : R.WeakTo (fun k => R.occupation (H k) (Q k)) μ)
    (he : Tendsto (fun k => R.occupation (H k) (Q k) (R.graph L)ᶜ) atTop (𝓝 0)) :
    R.Invariant μ := by
  have := hw.2.1
  refine R.invariant_by_tests μ (hw.support_ae (R.closed_reduced_graph _) he) fun f => ?_
  have ht := (tendsto_const_nhds (x := 2 * ‖f‖)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_retained L hH))
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' (hw.2.2 (R.changeTest f)).abs ht
    (fun k => R.occ_change (hQ k).1 _ _))

theorem occ_moment_bound (hh : h ∈ R.rates) (hH : Tendsto H atTop atTop)
    (hQ : ∀ k, R.CappedLaw (Q k)) {K : ℝ}
    (hb : ∀ᶠ k in atTop, R.processCost h (Q k) (H k) / (H k : ℝ≥0∞) ≤ ENNReal.ofReal K) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ k in atTop,
      IsProbabilityMeasure (R.occupation (H k) (Q k)) ∧
      (∫⁻ q, ENNReal.ofReal ‖q‖ ∂R.occupation (H k) (Q k)) ≤ C := by
  refine ⟨ENNReal.ofReal (3 * R.windowConst L h) * (2 + ENNReal.ofReal K * 2),
    by finiteness,?_⟩
  have ht := trim_bounded hH (1+(L:ℕ)) (f := fun j => R.processCost h (Q j) (H j)) hb
  filter_upwards [(tendsto_retained L hH).eventually (eventually_gt_atTop 0),ht] with k hn hk
  have := (hQ k).1.1.1
  refine ⟨R.occ_prob _ hn,(R.occ_moment hh (hQ k).1 hn).trans (mul_le_mul_right ?_ _)⟩
  rwa [retained_eq]

theorem occ_limit_cost (h : ℝ) (hH : Tendsto H atTop atTop)
    (hw : R.WeakTo (fun k => R.occupation (H k) (Q k)) μ) :
    R.lawCost h μ ≤ liminf (fun k => R.lawCost h (R.occupation (H k) (Q k))) atTop ∧
    R.lawCost h μ ≤ liminf (fun k => R.processCost h (Q k) (H k) / (H k : ℝ≥0∞)) atTop := by
  have hlo := hw.lintegral (R.cont_cost h)
  refine ⟨hlo,hlo.trans (trim_liminf hH (1+(L:ℕ))
    (f := fun k => R.processCost h (Q k) (H k)) ?_)⟩
  filter_upwards [(tendsto_retained L hH).eventually (eventually_gt_atTop 0)] with k hk
  exact (R.occ_cost_le h (Q k) hk).trans_eq (by rw [retained_eq])

theorem occupation_proof : R.occupationGoal := by
  intro L h hh Q H hH hQ occ c hb he
  obtain ⟨K,hK⟩ := hb
  obtain ⟨C,hC,hb⟩ := R.occ_moment_bound (Q := Q) hh hH hQ hK
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  have ht : IsTightMeasureSet (occ '' Ici N) := by
    apply tight_by_norm hC
    rintro _ ⟨k,hk,rfl⟩
    exact (hN k hk).2
  have hl (j : ℕ → ℕ) (μ : Measure (R.Pair L)) (hj : StrictMono j) (hw : R.WeakTo (occ ∘ j) μ) :
      R.FiniteLaw μ ∧ R.lawCost h μ ≤ liminf (R.lawCost h ∘ occ ∘ j) atTop ∧
        R.lawCost h μ ≤ liminf (c ∘ j) atTop := by
    have hH' := hH.comp hj.tendsto_atTop
    exact ⟨⟨R.occ_invariant (Q := Q ∘ j) hH' (fun k => hQ (j k)) hw (he.comp hj.tendsto_atTop),
      hw.integrable_norm hC (hj.tendsto_atTop.eventually (hb.mono fun _ h => h.2))⟩,
      R.occ_limit_cost (Q := Q ∘ j) h hH' hw⟩
  obtain ⟨j,μ,hj,hw,hc⟩ := weak_extract (ν := occ) (fun n hn => (hN n hn).1) ht c
  exact ⟨⟨N,ht⟩,hl,j,μ,hj,hw,(hl j μ hj hw).1,(hl j μ hj hw).2.2.trans_eq hc.liminf_eq⟩

end OWMR.Retail
