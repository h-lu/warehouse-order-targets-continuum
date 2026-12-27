module

public import Obligations.Midpoint

/-! Energy on the word rectangle, target mass, skips and the dynamic lower bound in §7. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

namespace WordData
variable {R : Retail} {C : R.Control L} (W : R.WordData C)

/-- Mesh width on the distinguished interval. Only positive mesh counts are used. -/
def width (N : ℕ) : ℝ := (W.β - W.α) / (N : ℝ)

/-- Endpoints P(x_j,y) in (7.5). -/
def node (N j : ℕ) (w : Fin (C.m+W.k) → R.Vec) : ℝ :=
  W.P (W.replace w (W.α + (j : ℝ) * W.width N))

/-- The integrated sum in (7.5). The integrand is independent of the replaced coordinate.
Division by β−α removes exactly the redundant scalar integral over that interval. -/
def energy (N : ℕ) : ℝ :=
  (∫ w in W.rect, ∑ j ∈ Finset.range N, |W.node N (j+1) w - W.node N j w|^2 /
    W.width N ∂volume) / (W.β - W.α)

/-- Linear interpolation in the one scalar input, keeping every other input unchanged. -/
def interpolate (N : ℕ) (w : Fin (C.m+W.k) → R.Vec) : ℝ :=
  W.node N 0 w + ∑ j ∈ Finset.range N,
    (W.node N (j+1) w - W.node N j w) *
      min 1 (max 0 ((w W.date W.store - W.α - (j : ℝ) * W.width N) / W.width N))

/-- Trigger level for the skip comparison. -/
def trigger : ℝ := W.κ / (4 * ((W.k : ℝ)+1))

end WordData

/-- The exact lower density bound and uniform discrete energy on the varying rectangle. -/
def energyGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∀ W : R.WordData C, R.Varying W →
      ∃ K d : ℝ, 0 < K ∧ 0 < d ∧
        ENNReal.ofReal d • (volume.restrict W.rect) ≤ (R.words (C.m+W.k)).restrict W.rect ∧
        (∀ N : ℕ, 1 ≤ N → W.energy N ∈ Icc 0 K) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ w ∈ W.rect,
          |W.interpolate N w - W.P w| < ε

/-- Test functions for the unnormalized lower bound (7.4). -/
def Test (C : R.Control L) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc (-R.LA L) C.pbar) ∧ ∀ x ∈ Icc (-R.LA L) C.pbar, 0 ≤ f x

/-- The piecewise linear argument with one constant for every mesh and every test function. -/
def interpolationGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∀ W : R.WordData C, R.Varying W →
      (∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → W.energy N ≤ K) →
      ∃ c : ℝ, 0 < c ∧ ∀ f, R.Test C f →
        (∀ N : ℕ, 1 ≤ N →
          c * (∫ x in W.interval, f x ∂volume)^2 ≤ ∫ w in W.rect, f (W.interpolate N w) ^ 2 ∂volume) ∧
        c * (∫ x in W.interval, f x ∂volume)^2 ≤ ∫ w in W.rect, f (W.P w) ^ 2 ∂volume

/-- Lemma 7.2. The measure on the event is not divided by its probability. -/
def massGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L) (μ : Measure (R.Pair L)),
    R.Ready h C → R.UniqueLaw h C μ → ∀ W : R.WordData C, R.Varying W →
      ∃ c : ℝ, 0 < c ∧ ∀ Q, R.Stationary μ Q → ∀ f, R.Test C f →
        ∀ t ≥ C.m+W.k,
          IntegrableOn (fun u : R.Process L => f (u t).1.2.2 ^ 2) (W.event t) Q ∧
          c * (∫ x in W.interval, f x ∂volume)^2 ≤ ∫ u in W.event t, f (u t).1.2.2 ^ 2 ∂Q

/-- Direction of absolute continuity before extracting an absolutely continuous part. -/
def componentGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L) (μ : Measure (R.Pair L)),
    R.Ready h C → R.UniqueLaw h C μ → ∀ W : R.WordData C, R.Varying W →
      volume.restrict W.interval ≪ R.positiveP μ ∧ HasAC (R.targets h μ)

/-- Distance to the finite set, truncated at 1. Only nonempty P is used below. -/
def distanceTo (P : Finset ℝ) (x : ℝ) : ℝ :=
  min 1 (sInf ((fun y => |x-y|) '' (P : Set ℝ)))

/-- Average flow conservation makes the competing set of positive-order levels nonempty. -/
def averageOrderGoal : Prop :=
  ∀ (L : ℕ+) (μ : Measure (R.Pair L)), R.FiniteLaw μ →
    Integrable R.quantity μ ∧ (∫ x, R.quantity x ∂μ) = (∫ D, ∑ i, D i ∂R.day) ∧
    0 < (∫ x, R.quantity x ∂μ) ∧ ∀ P, R.UsesP μ P → P.Nonempty

/-- Static interval estimate. This is only one ingredient of the dynamic lower bound. -/
def distanceGoal : Prop :=
  ∀ a b : ℝ, a < b →
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, 1 ≤ J → ∀ P : Finset ℝ, P.Nonempty → P.card ≤ J →
      Continuous (distanceTo P) ∧ (∀ x, distanceTo P x ∈ Icc 0 1) ∧
      c / (J : ℝ) ≤ ∫ x in Icc a b, distanceTo P x ∂volume

/-- Equation (7.6) on the positive-order word. It includes a competitor skipping at t
and looks back to the earlier large order. The constant precedes the competing law and list. -/
def skipGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L) (μ : Measure (R.Pair L)),
    R.Ready h C → R.UniqueLaw h C μ → ∀ W : R.WordData C, R.Varying W →
      ∃ K : ℝ, 0 < K ∧ ∀ (ν : Measure (R.Pair L)) P Q,
        R.FiniteLaw ν → R.UsesP ν P → R.Marginals Q μ ν →
        ∀ᵐ u ∂Q, ∀ t ≥ C.m+W.k, R.one u ∈ W.event t →
          distanceTo P (u t).1.1.2.2 ^ 2 ≤ K *
            ∑ j ∈ Finset.Icc (t-W.k) t, R.discrepancy W.trigger u j

/-- First compare all stationary competitors with their own possible state laws,
then use occupation limits for every list, initial stock and physical policy. -/
def dynamicLowerGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L) (μ : Measure (R.Pair L)),
    R.Ready h C → R.UniqueLaw h C μ → ∀ W : R.WordData C, R.Varying W →
      ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, 1 ≤ J →
        let bound := ENNReal.ofReal (C.c + c / (J : ℝ)^2)
        (∀ (ν : Measure (R.Pair L)) P, R.FiniteLaw ν → R.UsesP ν P → P.card ≤ J →
          bound ≤ R.lawCost h ν) ∧
        ∀ ξ : R.Stock L, R.Valid ξ →
          bound ≤ R.gJ h J ξ ∧
          ∀ (levels : Finset ℝ), levels.card ≤ J → ∀ (z : Seed) (π : R.Policy L z),
            R.Admissible levels ξ π → bound ≤ upperAverage (R.N h ξ π)

end OWMR.Retail
