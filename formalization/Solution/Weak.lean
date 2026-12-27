module

public import Solution.Window
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped BoundedContinuousFunction

theorem liminf_subsequence (c : ℕ → ℝ≥0∞) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (c ∘ j) atTop (𝓝 (liminf c atTop)) := by
  obtain ⟨u,hu,ht⟩ := exists_seq_tendsto_liminf (f := atTop) (u := c)
  obtain ⟨j,hj,hj'⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨u ∘ j,hj',hu.comp hj.tendsto_atTop⟩

theorem limsup_subsequence (c : ℕ → ℝ≥0∞) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (c ∘ j) atTop (𝓝 (limsup c atTop)) := by
  obtain ⟨u,hu,ht⟩ := exists_seq_tendsto_limsup (f := atTop) (u := c)
  obtain ⟨j,hj,hj'⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨u ∘ j,hj',hu.comp hj.tendsto_atTop⟩

theorem probability_ext {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : X →ᵇ ℝ, (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  let a : ProbabilityMeasure X := ⟨μ,inferInstance⟩
  let b : ProbabilityMeasure X := ⟨ν,inferInstance⟩
  have ht : Tendsto (fun _ : ℕ => a) atTop (𝓝 b) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      fun f => (h f) ▸ (tendsto_const_nhds (x := ∫ x, f x ∂μ))
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds ht)

variable {R : Retail} {L : ℕ+} {ν : ℕ → Measure (R.Pair L)} {μ : Measure (R.Pair L)}

theorem WeakTo.subseq (h : R.WeakTo ν μ) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    R.WeakTo (ν ∘ j) μ :=
  ⟨hj.eventually h.1,h.2.1,fun f => (h.2.2 f).comp hj⟩

theorem WeakTo.open_le (h : R.WeakTo ν μ) {G : Set (R.Pair L)} (hG : IsOpen G) :
    μ G ≤ liminf (fun k => ν k G) atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.1
  let u : ℕ → ProbabilityMeasure (R.Pair L) := fun i => ⟨ν (i+N),hN _ (Nat.le_add_left _ _)⟩
  have ht : Tendsto u atTop (𝓝 (⟨μ,h.2.1⟩ : ProbabilityMeasure (R.Pair L))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f =>
      (tendsto_add_atTop_iff_nat N).mpr (h.2.2 f)
  rw [← liminf_nat_add _ N]
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hG

theorem WeakTo.lintegral (h : R.WeakTo ν μ) {f : R.Pair L → ℝ} (hf : Continuous f) :
    (∫⁻ q, ENNReal.ofReal (f q) ∂μ) ≤
      liminf (fun k => ∫⁻ q, ENNReal.ofReal (f q) ∂ν k) atTop := by
  have hi := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := ν) (μ := μ) (f := fun q => max (f q) 0) (hf.max continuous_const)
    (fun _ => le_max_right _ _) (fun _ => h.open_le)
  simpa [ENNReal.ofReal_max] using hi

theorem WeakTo.support_ae (h : R.WeakTo ν μ) {G : Set (R.Pair L)} (hG : IsClosed G)
    (ht : Tendsto (fun k => ν k Gᶜ) atTop (𝓝 0)) : ∀ᵐ q ∂μ, q ∈ G :=
  ae_iff.mpr (le_antisymm ((h.open_le hG.isOpen_compl).trans_eq ht.liminf_eq) bot_le)

end OWMR.Retail
