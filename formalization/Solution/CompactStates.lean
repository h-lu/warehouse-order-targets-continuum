module

public import Solution.HitBox

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h c : ℝ} {V : R.State L → ℝ}
  {Q : Measure (R.Process L)} {μ : Measure (R.Pair L)}

theorem stationary_optimal (H : R.Constructed h c V) (hh : h ∈ R.rates) (hc : 0 ≤ c)
    (hu : R.FiniteLaw μ) (he : R.lawCost h μ = ENNReal.ofReal c)
    (hQ : R.Stationary μ Q) : ∀ᵐ u ∂Q, R.MinimizingPath h c V u := by
  have ho : ∀ᵐ u ∂Q, ∀ t, R.Optimal h c V (u t).1.1 (u t).1.2 := by
    apply ae_all_iff.mpr
    intro t
    have hm := (H.law hh hc hu).2.2 he
    rw [← hQ.2.1 t] at hm
    exact ae_of_ae_map (measurable_pi_apply t).fst.aemeasurable hm
  filter_upwards [ho,hQ.1.2,R.fresh_ae hQ.1.1] with u h₁ h₂ h₃ t
  exact ⟨h₃ t,(h₂ t).1,h₁ t,(h₂ t).2.2⟩

theorem stationary_subset {X : Set (R.State L)} (hQ : R.Stationary μ Q) (hc : IsClosed X)
    (he : ∀ᵐ u ∂Q, ∀ᶠ t in atTop, (u t).1.1 ∈ X) : μ.fst.support ⊆ X := by
  have := hQ.1.1.1
  have : IsProbabilityMeasure μ := by
    rw [← hQ.2.1 0,marginal]
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let S := fun t => {u : R.Process L | ∀ j ≥ t, (u j).1.1 ∈ X}
  have hm : Monotone S := fun _ _ h _ hu _ hj => hu _ (h.trans hj)
  have h₁ : 1 ≤ Q (⋃ t, S t) := by
    rw [← measure_univ (μ := Q)]
    exact measure_mono_ae (he.mono fun _ hu _ => mem_iUnion.mpr (eventually_atTop.1 hu))
  apply Measure.support_subset_of_isClosed hc
  apply ae_iff.mpr
  apply (prob_compl_eq_zero_iff hc.measurableSet).mpr
  refine le_antisymm prob_le_one (h₁.trans
    (le_of_tendsto (tendsto_measure_iUnion_atTop hm) (Eventually.of_forall fun t => ?_)))
  rw [Measure.fst_apply hc.measurableSet,← hQ.2.1 t,marginal,
    Measure.map_apply (by fun_prop) (hc.measurableSet.preimage measurable_fst)]
  exact measure_mono fun _ hu => hu _ le_rfl

theorem compactStates_proof : R.compactStatesGoal := by
  intro L h hh c V P M S K B H hB
  obtain ⟨hx,hn⟩ := R.compact_box H.2.2.1 hB.radius
  refine ⟨hx,hn,fun _ hs _ ha _ hd => R.compact_next H hB hs ha hd,
    fun _ => R.enters_box H hB,?_⟩
  intro μ hu he
  obtain ⟨Q,_,_,_,hs,_⟩ := (R.stationary_proof _ _ hu.1).1
  exact R.stationary_subset hs hx.isClosed (R.enters_box H hB hs.1
    (R.stationary_optimal H.1 hh H.2.1 hu he hs))

end OWMR.Retail
