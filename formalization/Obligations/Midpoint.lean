module

public import Obligations.Words

/-! Common demand, curvature and the delayed midpoint order in §7.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Truncation in (7.1). -/
def trunc (x : ℝ) : ℝ := min 1 |x|

/-- A joint path records both decisions before the same demand. -/
abbrev Joint (L : ℕ+) := R.Tape (R.Pair L × R.Pair L)

/-- First marginal path. -/
def one (u : R.Joint L) : R.Process L := fun t => ((u t).1.1, (u t).2)

/-- Second marginal path. -/
def twoPlans (u : R.Joint L) : R.Process L := fun t => ((u t).1.2, (u t).2)

/-- Both plans can have memory. The joint history sees neither the current nor future demands. -/
def Coupled (Q : Measure (R.Joint L)) : Prop :=
  R.Fresh Q ∧ R.Lawful (Q.map R.one) ∧ R.Lawful (Q.map R.twoPlans)

/-- Only the two marginal processes must be stationary. -/
def Marginals (Q : Measure (R.Joint L)) (μ ν : Measure (R.Pair L)) : Prop :=
  R.Coupled Q ∧ R.Stationary μ (Q.map R.one) ∧ R.Stationary ν (Q.map R.twoPlans)

/-- Availability of a coupling on identical fresh demands, even for different state laws. -/
def couplingGoal : Prop :=
  ∀ (L : ℕ+) (μ ν : Measure (R.Pair L)), R.Invariant μ → R.Invariant ν →
    ∃ Q : Measure (R.Joint L), R.Marginals Q μ ν

/-- Global slope bounds, local density of the sums and the uniform truncated Jensen gap. -/
def curvatureGoal : Prop :=
  R.ClosedDensities →
    (∃ K : ℝ, 0 < K ∧ ∀ i, ∀ x y : ℝ,
      |deriv (R.Gi i) x - deriv (R.Gi i) y| ≤ K * |x-y|) ∧
    (∀ i, let I := Ioo 0 (R.endpoint i)
          ∃ f, DensityOn (R.retailLaw i) I f ∧ ContinuousOn f I ∧
            ∀ x ∈ I, 0 < f x ∧ HasDerivAt (deriv (R.Gi i)) ((R.H i + R.P i) * f x) x) ∧
    ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s ∈ C.bandSet, ∀ i, ∀ z : ℝ,
        let y := R.u i h - (C.f s).1 i
        c₀ * trunc (y-z)^2 ≤ (R.Gi i y + R.Gi i z)/2 - R.Gi i ((y+z)/2)

/-- Quantity as a function of a state-action pair. -/
def quantity (x : R.Pair L) := R.order x.1 x.2

/-- Z(t), including the test on the maximum of the two order quantities. -/
def discrepancy (κ : ℝ) (u : R.Joint L) (t : ℕ) : ℝ :=
  let x := (u t).1.1
  let y := (u t).1.2
  if κ ≤ max (R.quantity x) (R.quantity y) then trunc (x.2.2 - y.2.2)^2 else 0

/-- Time-t midpoint of the two reduced state-action pairs. -/
def midPair (u : R.Joint L) (t : ℕ) : R.Pair L :=
  (1/2 : ℝ) • ((u t).1.1 + (u t).1.2)

/-- Residual W in reduced coordinates. -/
def residual (x : R.Pair L) : ℝ := (∑ i, x.2.1 i) - R.front x.1

/-- A simulated third plan uses only pre-demand information from the two trajectories. -/
def CausalMap (Q : Measure (R.Joint L)) (F : R.Joint L → R.Process L) : Prop :=
  Measurable F ∧ R.Lawful (Q.map F) ∧
  (∀ᵐ u ∂Q, ∀ t, (F u t).2 = (u t).2) ∧
  ∀ t, ∃ f, Measurable f ∧ ∀ᵐ u ∂Q, (F u t).1 = f (R.seen t u)

/-- One causal deferral of the midpoint order. The split returns to its original
value one date after receipt, by sending exactly the quantities cut at receipt. -/
def Deferral (h κ γ : ℝ) (u : R.Joint L) (t : ℕ) (v : R.Process L) : Prop :=
  let θ := γ * R.discrepancy κ u t
  let k := t + (L : ℕ)
  let m := R.midPair u
  let x := fun j => (v j).1
  0 ≤ θ ∧ θ ≤ R.quantity (m t) ∧ (x 0).1 = (m 0).1 ∧
  (∀ j, R.quantity (x j) = R.quantity (m j) - (if j = t then θ else 0)
    + (if j = t+1 then θ else 0)) ∧
  (∀ j, j ≠ k → (x j).2.1 = (m j).2.1 ∧ R.cost h (x j).1 (x j).2 = R.cost h (m j).1 (m j).2) ∧
  (∀ j ≥ k+2, x j = m j) ∧
  (∃ d : R.Vec, 0 ≤ d ∧ d ≤ (R.decode (m k).1 (m k).2).2 ∧
    (∑ i, d i) = max (θ - R.residual (m k)) 0 ∧ (x k).2.1 = (m k).2.1 + d ∧
    R.front (x k).1 = R.front (m k).1 + θ ∧
    (R.decode (x (k+1)).1 (x (k+1)).2).2 = (R.decode (m (k+1)).1 (m (k+1)).2).2 + d) ∧
  R.cost h (x k).1 (x k).2 + h*θ ≤
    (R.cost h (u k).1.1.1 (u k).1.1.2 + R.cost h (u k).1.2.1 (u k).1.2.2)/2

/-- The first path minimizes on the band. -/
def Reference (C : R.Control L) (Q : Measure (R.Joint L)) : Prop :=
  ∀ᵐ u ∂Q, ∀ t, (u t).1.1.1 ∈ C.bandSet ∧ (u t).1.1.2 = C.f (u t).1.1.1

/-- Pathwise cost on a finite comparison window. -/
def pathSum (h : ℝ) (u : R.Process L) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, R.cost h (u j).1.1 (u j).1.2

/-- One comparison and all disjoint complete comparisons in a residue class.
The third plan may depend on the horizon and on the residue class. -/
def deferralGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∀ κ : ℝ, 0 < κ → ∃ γ : ℝ, 0 < γ ∧ γ ≤ min (1/4) (κ/2) ∧
      ∀ Q, R.Coupled Q → R.Reference C Q →
        (∀ t, ∃ F, R.CausalMap Q F ∧ ∀ᵐ u ∂Q, R.Deferral h κ γ u t (F u)) ∧
        ∀ N j : ℕ, j < (L : ℕ)+2 →
          let dates := (Finset.range N).filter fun t => t % ((L : ℕ)+2) = j ∧ t+(L : ℕ)+2 ≤ N
          ∃ F, R.CausalMap Q F ∧ ∀ᵐ u ∂Q,
            (F u 0).1.1 = (R.midPair u 0).1 ∧ (F u N).1.1 = (R.midPair u N).1 ∧
            R.pathSum h (F u) N + h * γ * (∑ t ∈ dates, R.discrepancy κ u t) ≤
              (R.pathSum h (R.one u) N + R.pathSum h (R.twoPlans u) N)/2

/-- Lemma 7.1 with the same constants for all comparison laws and all dates. -/
def midpointGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∀ κ : ℝ, 0 < κ → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ K = (((L : ℕ) : ℝ)+2)/(2*c) ∧
      (∀ Q, R.Coupled Q → R.Reference C Q →
        (∀ᵐ u ∂Q, ∀ t, (u t).1.2.1 ∈ C.bandSet ∧ (u t).1.2.2 = C.f (u t).1.2.1) →
        ∀ x y, (∀ᵐ u ∂Q, (u 0).1.1.1 = x ∧ (u 0).1.2.1 = y) → ∀ t : ℕ,
          c * (∫ u, R.discrepancy κ u t ∂Q) ≤
            (C.V x + C.V y)/2 - C.V ((1/2 : ℝ) • (x+y))) ∧
      ∀ (μ ν : Measure (R.Pair L)) Q, R.Marginals Q μ ν → R.Reference C Q →
        R.FiniteLaw μ → R.FiniteLaw ν → ∀ D : ℝ, 0 ≤ D →
          R.lawCost h ν = ENNReal.ofReal (C.c + D) →
          limsup (fun N : ℕ => (∑ t ∈ Finset.range N,
            ∫ u, R.discrepancy κ u t ∂Q) / (N : ℝ)) atTop ≤ K * D

end OWMR.Retail
