module

public import Solution.Recover

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h c : ℝ} {V : R.State L → ℝ} {μ : Measure (R.Pair L)}
  {S K : ℝ → ℝ} {β m : ℕ → ℝ} {v : ℕ → R.State L → ℝ}

theorem Vanishing.law_optimal (H : R.Vanishing h c V S K β m v) (hh : h ∈ R.rates)
    (hu : R.FiniteLaw μ) (he : (R.lawCost h μ).toReal = c) :
    ∀ᵐ q ∂μ, R.Optimal h c V q.1 q.2 := by
  let f := fun n (q : R.Pair L) => R.dp h (β n) (v n) q.1 q.2 - v n q.1
  have hs := fun n => (R.slack_proof L h hh μ hu).2 _ (H.discount n) _ _ (H.facts n)
  have ht : Tendsto (fun n => ∫ q, f n q ∂μ) atTop (𝓝 0) := by
    have ht' := (tendsto_const_nhds (x := (R.lawCost h μ).toReal)).sub H.gain
    rw [he,sub_self] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun n => integral_nonneg_of_ae (hs n).2.2.1)
      (fun n => (hs n).2.2.2.2.trans_eq (congrArg (· - _) he))
  have hz := vanishing_integral (f := f) (fun n => (hs n).2.1)
    (fun n => (hs n).2.2.1) ht
  filter_upwards [hz,hu.1.2.1] with q hq hg
  exact ⟨hg.2,le_antisymm (H.le hg.1 hg.2) (sub_nonpos.mp (hq _ (H.gap_limit hg.1 hg.2)))⟩

theorem Constructed.law (H : R.Constructed h c V) (hh : h ∈ R.rates)
    (hc : 0 ≤ c) (hu : R.FiniteLaw μ) :
    ENNReal.ofReal c ≤ R.lawCost h μ ∧ R.lawCost h μ < ⊤ ∧
      (R.lawCost h μ = ENNReal.ofReal c → ∀ᵐ q ∂μ, R.Optimal h c V q.1 q.2) := by
  obtain ⟨_,_,_,_,_,h'⟩ := H.1.recover hh
  have hf := R.law_finite hh hu
  refine ⟨(ENNReal.ofReal_le_ofReal (h'.law_le hh hu)).trans_eq
    (ENNReal.ofReal_toReal hf.ne),hf,fun he => h'.law_optimal hh hu ?_⟩
  rw [he,ENNReal.toReal_ofReal hc]

end OWMR.Retail
