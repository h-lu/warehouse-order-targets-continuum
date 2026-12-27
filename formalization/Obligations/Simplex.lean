module

public import Obligations.Rare
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Lead-time supplement, Step 2. Successive beta integrals and varying-dimensional moments. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- A word of individual shortfalls. The first index is the date. -/
def shortWord (L : ℕ) (w : Fin L → R.Vec) : Fin L → R.Vec :=
  fun j i => R.A i - w j i

/-- Actual product law of the shortfalls. -/
def shortWords (L : ℕ) := (R.words L).map (R.shortWord L)

/-- Positive slack at the simplex boundary. -/
def slack (L : ℕ) (x : Fin L → R.Vec) : ℝ := max (R.d - R.X L x) 0

/-- Simplex including its faces. -/
def simplex (L : ℕ) : Set (Fin L → R.Vec) := {x | 0 ≤ x ∧ R.X L x ≤ R.d}

/-- The region of applicability of the local densities, up to null coordinate faces. -/
def smallBox (L : ℕ) (δ : ℝ) : Set (Fin L → R.Vec) :=
  {x | ∀ j i, x j i ∈ Ioc 0 δ}

/-- The contribution of the discarded region to the actual first moment. -/
def outside (δ : ℝ) (L : ℕ) : ℝ :=
  ∫ x in (R.smallBox L δ)ᶜ, R.slack L x ∂R.shortWords L

/-- Reinstating any one independent entry gives the uniform bound summed over nL
entries. Zero coordinates have zero actual probability by atomlessness. -/
def discardedGoal : Prop :=
  (∀ L, R.shortWords L = Measure.pi (fun _ : Fin L => Measure.pi R.shortfall) ∧
    R.EZ L = (∫ x, R.slack L x ∂R.shortWords L)) ∧
  ∀ δ ∈ Ioo 0 R.d, (∀ i, 0 < (R.shortfall i).real (Iic (δ/2))) ∧
    (∀ L : ℕ, R.outside δ L ∈ Icc 0
      (R.d * (L : ℝ) * ∑ i, R.rare L (R.d-δ/2) / (R.shortfall i).real (Iic (δ/2)))) ∧
    Asymptotics.IsLittleO atTop (R.outside δ) R.EZ

/-- Real beta integral in a slice of the simplex. -/
def betaSliceGoal : Prop :=
  ∀ a b r : ℝ, 0 < a → 0 < b → 0 < r →
    let f := fun x : ℝ => x ^ (a-1) * (r-x) ^ (b-1)
    IntegrableOn f (Ioo 0 r) volume ∧
      (∫ x in Ioo 0 r, f x ∂volume) =
        r ^ (a+b-1) * Real.Gamma a * Real.Gamma b / Real.Gamma (a+b)

/-- Positive density coefficients and exponents. -/
def Powers (c p : R.Vec) : Prop := ∀ i, 0 < c i ∧ 0 < p i

/-- Unnormalized Dirichlet integrand, including one power of the remaining slack. -/
def weight (c p : R.Vec) (L : ℕ) (x : Fin L → R.Vec) : ℝ :=
  (R.d - R.X L x) * ∏ j, ∏ i, c i * (x j i) ^ (p i - 1)

/-- The normalized law on the actual nL-dimensional simplex, distinct from the demand law. -/
def normalized (c p : R.Vec) (L : ℕ) : Measure (Fin L → R.Vec) :=
  (volume.restrict (R.simplex L)).withDensity
    (fun x => ENNReal.ofReal (R.weight c p L x / R.simplexScale c p L))

/-- Dirichlet shape including two for the remaining slack. -/
def shape (p : R.Vec) (L : ℕ) : ℝ := (L : ℝ) * (∑ i, p i) + 2

/-- Sum of all shortfalls at one retailer. -/
def row (i : Fin R.n) (L : ℕ) (x : Fin L → R.Vec) : ℝ := ∑ j, x j i

/-- Sum of squares of the nL shortfalls. -/
def squareSum (L : ℕ) (x : Fin L → R.Vec) : ℝ := ∑ j, ∑ i, x j i ^ 2

/-- The simplex integral, including normalization, first moments, variances and all squares. -/
def simplexGoal : Prop :=
  ∀ c p, R.Powers c p → ∀ L : ℕ, 0 < L →
    let ν := R.normalized c p L
    let a := R.shape p L
    0 < R.simplexScale c p L ∧ IntegrableOn (R.weight c p L) (R.simplex L) volume ∧
    (∫ x in R.simplex L, R.weight c p L x ∂volume) = R.simplexScale c p L ∧
    IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ R.simplex L ∧ ∀ j i, 0 < x j i) ∧
    (∀ i, let m := R.d * (L : ℝ) * p i / a
          Integrable (R.row i L) ν ∧ Integrable (fun x => (R.row i L x - m)^2) ν ∧
          (∫ x, R.row i L x ∂ν) = m ∧
          (∫ x, (R.row i L x - m)^2 ∂ν) =
            R.d^2 * (L : ℝ) * p i * (a - (L : ℝ) * p i) / (a^2 * (a+1))) ∧
    Integrable (R.squareSum L) ν ∧ (∫ x, R.squareSum L x ∂ν) =
      R.d^2 * (L : ℝ) * (∑ i, p i * (p i+1)) / (a * (a+1))

/-- Convergence in probability with a different probability space at every L. -/
def Concentrates (ν : (L : ℕ) → Measure (Fin L → R.Vec))
    (f : (L : ℕ) → (Fin L → R.Vec) → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L => ν L {x | ε ≤ |f L x - a|}) atTop (𝓝 0)

/-- Concentration of the row totals and the maximum entry. -/
def dirichletGoal : Prop :=
  ∀ c p, R.Powers c p →
    let ν := R.normalized c p
    Tendsto (fun L => ∫ x, R.squareSum L x ∂ν L) atTop (𝓝 0) ∧
    (∀ i, R.Concentrates ν (R.row i) (R.d * p i / (∑ k, p k))) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun L => ν L (R.smallBox L δ)ᶜ) atTop (𝓝 0)

end OWMR.Retail
