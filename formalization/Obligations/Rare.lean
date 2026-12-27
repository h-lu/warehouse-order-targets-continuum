module

public import Obligations.Analysis

/-! Lead-time supplement, Step 1. Only the retail data are fixed as L grows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- One-date total shortfall. -/
def short (D : R.Vec) : ℝ := R.total - ∑ i, D i

/-- F_L, also for L = 0. -/
def rare (L : ℕ) (r : ℝ) : ℝ := (R.words L).real {w | R.T L w ≤ r}

/-- One-date Laplace transform. -/
def laplace (t : ℝ) : ℝ := ∫ D, Real.exp (-t * R.short D) ∂R.day

/-- Marginal difference in the exact root identity. -/
def marginalLoss (L : ℕ) (z : ℝ) : ℝ :=
  let u := R.U (R.threshold L)
  deriv R.G u - deriv R.G (u-z)

/-- Same statistic as in the article, including the empty sum in the supporting estimates. -/
def shortfallGoal : Prop :=
  (∀ L : ℕ, ∀ w, R.T L w = (L : ℝ) * R.total - R.X L w ∧
    R.Z L w = max (R.d - R.T L w) 0) ∧
  (∀ L : ℕ, 0 < R.EZ L ∧ Integrable (R.Z L) (R.words L)) ∧
  (∀ r : ℝ, R.rare 0 r = if 0 ≤ r then 1 else 0) ∧
  (R.day {D | R.short D = 0} = 0) ∧
  ∀ᵐ D ∂R.stream, Tendsto (fun L : ℕ => R.T L (fun j => D j.val)) atTop atTop

/-- The threshold is eventually a root, without a global root assumption at small L. -/
def rootGoal : Prop :=
  (∀ h ∈ R.rates, Tendsto (fun L => R.B L h) atTop (𝓝 h)) ∧
  Tendsto R.threshold atTop (𝓝 0) ∧
  ∀ᶠ L in atTop, R.threshold L < R.Hmin ∧ R.B L (R.threshold L) = 0 ∧
    R.threshold L = (∫ w, R.marginalLoss L (R.Z L w) ∂R.words L) ∧
    R.threshold L ≤ (R.Hmin + R.Pmin) * R.rare L R.d

/-- Exponential estimate at each t, then the superexponential root limit. -/
def rareBoundGoal : Prop :=
  (∀ t : ℝ, 0 < t → R.laplace t ∈ Ioo 0 1 ∧
    ∀ L : ℕ, R.rare L R.d ≤ Real.exp (t*R.d) * R.laplace t ^ L) ∧
  Tendsto R.laplace atTop (𝓝 0) ∧
  Tendsto (fun L : ℕ => R.threshold L ^ ((L : ℝ)⁻¹)) atTop (𝓝 0)

/-- Count shortfall summands between ε and 2ε. Iterate with a fixed δ and k.
The implied constant may depend on δ and k, never on L. -/
def concentrationGoal : Prop :=
  (∀ ε r : ℝ, 0 < ε → 2*ε < r → r ≤ R.d →
    let p := R.day.real {D | R.short D ∈ Icc ε (2*ε)}
    0 < p ∧ ∀ L : ℕ, 0 < L →
      (L : ℝ)*p*R.rare L (r-2*ε) ≤ (L : ℝ)*p*R.rare (L-1) (r-2*ε) ∧
      (L : ℝ)*p*R.rare (L-1) (r-2*ε) ≤ (r/ε)*R.rare L r) ∧
  ∀ δ ∈ Ioo 0 R.d,
    (∀ L : ℕ, (δ/2)*R.rare L (R.d-δ/2) ≤ R.EZ L) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ L in atTop, R.rare L (R.d-δ) / R.EZ L ≤ C / (L : ℝ)^k

/-- Local slope from the density of each Yᵢ at the zero-price quantile. -/
def inverseDensityGoal : Prop :=
  ∀ f, R.LocalY f → 0 < R.kappa f ∧
    (∀ i, HasDerivAt (R.u i) (((R.H i + R.P i) * f i (R.u i 0))⁻¹) 0) ∧
    HasDerivAt R.U (R.kappa f)⁻¹ 0 ∧ HasDerivAt (deriv R.G) (R.kappa f) (R.U 0) ∧
    (∃ δ : ℝ, 0 < δ ∧
      let I := Ioo (R.U 0 - δ) (R.U 0 + δ)
      ContinuousOn (deriv (deriv R.G)) I ∧ ∀ x ∈ I, DifferentiableAt ℝ (deriv R.G) x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ ∈ Ioo 0 R.d,
      ∀ᶠ L in atTop, ∀ z ∈ Ioc 0 δ, |R.marginalLoss L z / z - R.kappa f| ≤ ε

/-- Control of the exceptional contribution and the first equivalent, supplement (2). -/
def thresholdEquivalentGoal : Prop :=
  (∀ δ ∈ Ioo 0 R.d,
    Asymptotics.IsLittleO atTop (fun L =>
      ∫ w in {w | δ < R.Z L w}, R.marginalLoss L (R.Z L w) ∂R.words L) R.EZ ∧
    Asymptotics.IsLittleO atTop (fun L =>
      ∫ w in {w | δ < R.Z L w}, R.Z L w ∂R.words L) R.EZ) ∧
  ∀ f, R.LocalY f →
    Asymptotics.IsEquivalent atTop R.threshold (fun L => R.kappa f * R.EZ L)

end OWMR.Retail
