module

public import Statement
public import Solution.Lead
public import Solution.CommonGain
public import Solution.Transition
public import Solution.Rate

/-! Verified solution of the independently reviewed frozen statements.
This module never imports Challenge. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR

/-- Article Proposition 3.1 together with (3.2) for the same optimizing coordinate,
the dynamic relaxation, the strict upper-side gap and the specified attainable level. -/
theorem proposition_3_1 :
  ∀ (R : Retail) (L : ℕ+) (h : ℝ), h ∈ R.rates →
    ∃ a c : ℝ, R.BestReceipt L h a ∧ R.Gain L h c ∧
      deriv (R.receipt L h) (R.edge L) = -R.B L h ∧
      (a ≤ R.edge L ↔ h ≤ R.threshold L) ∧ 0 ≤ R.receipt L h a ∧
      (∀ s : R.State L, R.PhysicalState s →
        R.relaxed h s = ENNReal.ofReal (R.receipt L h a)) ∧
      R.receipt L h a ≤ c ∧
      (c = R.receipt L h a ↔ h ≤ R.threshold L) ∧
      (R.threshold L < h → R.receipt L h a < c) ∧
      (h ≤ R.threshold L → R.BaseStock L h (R.U h - a) c) := by
  exact Tasks.balance_from fun R =>
    ⟨R.receipt_analysis, fun _ _ hξ _ _ hπ => R.safe_admissible hξ hπ,
      R.freeValue_proof, R.fit_proof, R.physicalBalance_proof, R.common_gain⟩

/-- Article Theorem 2.3. The left side includes the threshold unconditionally.
Both strict inequalities in (2.15) are needed only for the right-hand conclusions. -/
theorem theorem_2_3 :
  ∀ (R : Retail) (L : ℕ+),
    (∀ h ∈ Ioc 0 (R.threshold L),
      ∃ S c : ℝ, R.Gain L h c ∧ R.BaseStock L h S c) ∧
    (R.Interior L → R.RightOf L fun h =>
      ∃ (c : ℝ) (μ : Measure (R.Pair L)), R.RightConclusions h c μ) := by
  exact Tasks.assemble_transition proposition_3_1 fun R =>
    ⟨R.threshold_proof, R.transitionWitness_proof⟩

/-- Article Theorem 2.4. The same uniquely optimal law has an absolutely continuous component
in its positive-order target measure. The two additive bounds on the physical infimum are
(2.16) with the finite gain added to both sides, so no extended-real subtraction is needed. -/
theorem theorem_2_4 :
  ∀ (R : Retail) (L : ℕ+), R.Interior L → R.ClosedDensities →
    R.RightOf L fun h =>
      ∃ (c : ℝ) (μ : Measure (R.Pair L)), R.RightConclusions h c μ ∧
        Retail.HasAC (R.targets h μ) ∧
        ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
          ∀ J : ℕ, 2 ≤ J → ∀ ξ : R.Stock L, R.Valid ξ →
            ENNReal.ofReal (c + lo / (J : ℝ)^2) ≤ R.gJ h J ξ ∧
            R.gJ h J ξ ≤ ENNReal.ofReal (c + hi / (J : ℝ)^2) := by
  exact Tasks.assemble_rate Retail.rateWitness_proof

/-- Lead-time supplement Proposition 1. Retail data stay fixed as the positive integer lead grows.
Only (2) and (3) require the respective local density hypotheses. -/
theorem supplement_proposition_1 :
  ∀ R : Retail,
    (∀ L : ℕ, 0 < L →
      (∀ w, R.Z L w = max (R.d - R.T L w) 0) ∧
      R.cutoffSet L = Ioc 0 (R.threshold L) ∧ 0 < R.threshold L) ∧
    Tendsto (fun L : ℕ => R.threshold L ^ ((L : ℝ)⁻¹)) atTop (𝓝 0) ∧
    (∀ f, R.LocalY f →
      Asymptotics.IsEquivalent atTop R.threshold (fun L => R.kappa f * R.EZ L) ∧
      ∀ c p β, R.PowerTails c p β →
        Asymptotics.IsEquivalent atTop R.EZ (R.gammaScale c p β)) := by
  exact Tasks.assemble_supplement fun R => ⟨Tasks.analytic_proof R, Tasks.lead_proof R⟩

end OWMR
