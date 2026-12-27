module

public import Obligations.Simplex

/-! The density ratio on the simplex and the two equivalents in the lead-time supplement. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- A common small positive interval for all n density ratios. -/
def Ratios (c p β : R.Vec) (δ : ℝ) (q : Fin R.n → ℝ → ℝ) : Prop :=
  R.Powers c p ∧ δ ∈ Ioo 0 R.d ∧
  ∀ i, Measurable ((Ioc 0 δ).indicator (q i)) ∧ (∀ x ∈ Ioc 0 δ, 0 < q i x) ∧
    DensityOn (R.shortfall i) (Ioc 0 δ) (fun x => c i * x ^ (p i-1) * q i x) ∧
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ)) (fun x => q i x - 1 - β i*x) id

/-- The ratio product is zero off the region where the local expansion is used. -/
def productRatio (δ : ℝ) (q : Fin R.n → ℝ → ℝ) (L : ℕ) (x : Fin L → R.Vec) : ℝ :=
  (R.smallBox L δ).indicator (fun u => ∏ j, ∏ i, q i (u j i)) x

/-- The exponential correction in supplement (3), before exponentiation. -/
def logLimit (p β : R.Vec) : ℝ := R.d / (∑ i, p i) * ∑ i, p i * β i

/-- Uniform control of all coordinates and of the logarithmic error at zero. -/
def ratioGoal : Prop :=
  ∀ c p β, R.PowerTails c p β →
    ∃ δ q, R.Ratios c p β δ q ∧
      (∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ Ioc 0 δ, |Real.log (q i x)| ≤ C*x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η ∈ Ioc 0 δ,
        ∀ i, ∀ x ∈ Ioc 0 η, |Real.log (q i x) - β i*x| ≤ ε*x

/-- Exact change of measure on the small box, with the omitted region kept separately. -/
def ratioIntegralGoal : Prop :=
  ∀ c p β δ q, R.Ratios c p β δ q →
    ∀ L : ℕ, 0 < L →
      Integrable (R.productRatio δ q L) (R.normalized c p L) ∧
      R.EZ L = R.outside δ L + R.simplexScale c p L *
        (∫ x, R.productRatio δ q L x ∂R.normalized c p L)

/-- Uniform domination, log error in probability, and bounded convergence for the
normalized expectation on the changing probability spaces. -/
def ratioLimitGoal : Prop :=
  ∀ c p β δ q, R.Ratios c p β δ q → ∀ C : ℝ, 0 < C →
    (∀ i, ∀ x ∈ Ioc 0 δ, |Real.log (q i x)| ≤ C*x) →
    let ν := R.normalized c p
    let f := R.productRatio δ q
    (∀ L : ℕ, 0 < L → ∀ᵐ x ∂ν L, f L x ∈ Icc 0 (Real.exp (C * R.d))) ∧
    R.Concentrates ν (fun L x =>
      Real.log (f L x) - ∑ i, β i * R.row i L x) 0 ∧
    R.Concentrates ν f (Real.exp (R.logLimit p β)) ∧
    Tendsto (fun L => ∫ x, f L x ∂ν L) atTop (𝓝 (Real.exp (R.logLimit p β)))

/-- Evaluation of the truncated first moment under the Step 2 shortfall expansion. -/
def gammaEquivalentGoal : Prop :=
  ∀ c p β, R.PowerTails c p β →
    (∀ L : ℕ, 0 < L → 0 < R.gammaScale c p β L) ∧
    Asymptotics.IsEquivalent atTop R.EZ (R.gammaScale c p β)

end OWMR.Retail
