module

public import Obligations.Balance
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! Expected occupations in Appendix A.3 and escape of list levels in §6. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- The number of retained dates. The first date is 1, the last is H−1−L. -/
def retained (L : ℕ+) (H : ℕ) : ℕ := H - 1 - (L : ℕ)

/-- Expected state-action occupation, including pre-entry dates of the clipped process. -/
def occupation (H : ℕ) (Q : Measure (R.Process L)) : Measure (R.Pair L) :=
  ((retained L H : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (retained L H), R.marginal Q (j+1)

/-- Total expected cost of all dates in the window, with an arbitrary initial law. -/
def processCost (h : ℝ) (Q : Measure (R.Process L)) (H : ℕ) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range H, R.lawCost h (R.marginal Q t)

/-- Probability convergence tested by all bounded continuous functions on the ambient space. -/
def WeakTo (ν : ℕ → Measure (R.Pair L)) (μ : Measure (R.Pair L)) : Prop :=
  (∀ᶠ k in atTop, IsProbabilityMeasure (ν k)) ∧ IsProbabilityMeasure μ ∧
  ∀ f : R.Pair L →ᵇ ℝ, Tendsto (fun k => ∫ x, f x ∂ν k) atTop (𝓝 (∫ x, f x ∂μ))

/-- Signed physical graph and transition law, for both random reduced starts and clipped paths. -/
def CappedLaw (Q : Measure (R.Process L)) : Prop :=
  R.FreeLaw Q ∧ ∀ᵐ u ∂Q, ∀ t, (u t).1.2.1 ≤ (u t).1.1.1

/-- Closed feasible graph in the reduced model. -/
def graph (L : ℕ+) : Set (R.Pair L) := {sa | R.Reduced sa.1 ∧ R.Allowed sa.1 sa.2}

/-- The complete receipt window controls purchase sizes even at random starts. -/
def windowBoundGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates →
    IsClosed (R.graph L) ∧ IsClosed {sa : R.Pair L | R.PhysicalState sa.1 ∧ R.Capped sa.1 sa.2} ∧
    Continuous (fun sa : R.Pair L => R.cost h sa.1 sa.2) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : Measure (R.Process L)), R.CappedLaw Q →
      ∀ H, 0 < retained L H →
        let occ := R.occupation H Q
        let n := retained L H
        IsProbabilityMeasure occ ∧
        (∫⁻ sa, ENNReal.ofReal ‖sa‖ ∂occ) ≤ ENNReal.ofReal K *
          (((H : ℝ≥0∞) + R.processCost h Q H) / (n : ℝ≥0∞)) ∧
        R.lawCost h occ ≤ R.processCost h Q H / (n : ℝ≥0∞) ∧
        ∀ f : R.State L →ᵇ ℝ,
          let P := fun sa : R.Pair L => ∫ D, f (R.nextState sa.1 sa.2 D) ∂R.day
          Continuous P ∧ |∫ sa, P sa - f sa.1 ∂occ| ≤ 2 * ‖f‖ / (n : ℝ)

/-- Tightness, lower semicontinuity and invariance. Initial laws may vary. -/
def occupationGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates →
    ∀ (Q : ℕ → Measure (R.Process L)) (H : ℕ → ℕ),
      Tendsto H atTop atTop → (∀ k, R.CappedLaw (Q k)) →
      let occ := fun k => R.occupation (H k) (Q k)
      let costH := fun k => R.processCost h (Q k) (H k) / (H k : ℝ≥0∞)
      (∃ K : ℝ, ∀ᶠ k in atTop, costH k ≤ ENNReal.ofReal K) →
      Tendsto (fun k => occ k (R.graph L)ᶜ) atTop (𝓝 0) →
      (∃ N : ℕ, IsTightMeasureSet (occ '' Ici N)) ∧
      (∀ (j : ℕ → ℕ) (μ : Measure (R.Pair L)), StrictMono j → R.WeakTo (occ ∘ j) μ →
        R.FiniteLaw μ ∧ R.lawCost h μ ≤ liminf (R.lawCost h ∘ occ ∘ j) atTop ∧
          R.lawCost h μ ≤ liminf (costH ∘ j) atTop) ∧
      ∃ (j : ℕ → ℕ) (μ : Measure (R.Pair L)), StrictMono j ∧ R.WeakTo (occ ∘ j) μ ∧
        R.FiniteLaw μ ∧ R.lawCost h μ ≤ liminf costH atTop

/-- Lemma 4.1 with the original physical horizon sequence. All discount, state, and action
bounds are absent from the hypotheses on these competitors. -/
def physicalOccupationGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ ξ : R.Stock L, R.Valid ξ →
    ∀ (z : ℕ → Seed) (π π' : (k : ℕ) → R.Policy L (z k)) (T : ℕ → ℕ) (c : ℝ), 0 ≤ c →
      (∀ k, R.Admissible univ ξ (π k) ∧ R.Clipped h ξ (π k) (π' k)) →
      Tendsto T atTop atTop →
      Tendsto (fun k => R.N h ξ (π k) (T k) / (T k : ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal c)) →
      let H := fun k => T k - R.longest
      let Q := fun k => R.transformedLaw h ξ (π' k)
      let occ := fun k => R.occupation (H k) (Q k)
      (∀ k, R.CappedLaw (Q k) ∧ R.processCost h (Q k) = R.M h ξ (π' k)) ∧
      Tendsto (fun k => occ k (R.graph L)ᶜ) atTop (𝓝 0) ∧
      ∃ (j : ℕ → ℕ) (μ : Measure (R.Pair L)), StrictMono j ∧ R.WeakTo (occ ∘ j) μ ∧
        R.FiniteLaw μ ∧ R.lawCost h μ ≤ ENNReal.ofReal c

/-- A restriction in p coordinates with every zero order left unconstrained. -/
def UsesP (μ : Measure (R.Pair L)) (P : Finset ℝ) : Prop :=
  ∀ sa ∈ μ.support, 0 < R.order sa.1 sa.2 → sa.2.2 ∈ P

/-- The physical lists, policies and observation times can all vary. Both the chosen
upper averages and the costs at the selected horizons converge to the optimized infimum. -/
def listSequenceGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ J : ℕ, 1 ≤ J → ∀ ξ : R.Stock L, R.Valid ξ →
    R.gJ h J ξ < ⊤ ∧
    ∃ (S : ℕ → Finset ℝ) (z : ℕ → Seed) (π : (k : ℕ) → R.Policy L (z k)) (T : ℕ → ℕ),
      (∀ k, (S k).card ≤ J ∧ R.Admissible (S k) ξ (π k) ∧ k+1 ≤ T k ∧
        upperAverage (R.N h ξ (π k)) < ⊤) ∧
      Tendsto (fun k => upperAverage (R.N h ξ (π k))) atTop (𝓝 (R.gJ h J ξ)) ∧
      Tendsto (fun k => R.N h ξ (π k) (T k) / (T k : ℝ≥0∞)) atTop (𝓝 (R.gJ h J ξ))

/-- Pad each list to length J and extract an extended-real limit. Only finite levels
can remain at support points with strictly positive q. -/
def escapingLevelsGoal : Prop :=
  ∀ (L : ℕ+) (J : ℕ), 1 ≤ J →
    ∀ (ν : ℕ → Measure (R.Pair L)) (μ : Measure (R.Pair L)), R.WeakTo ν μ →
      ∀ P : ℕ → Finset ℝ, (∀ k, (P k).card ≤ J) →
        (∀ᶠ k in atTop, ∀ᵐ sa ∂ν k, 0 < R.order sa.1 sa.2 → sa.2.2 ∈ P k) →
        ∃ (j : ℕ → ℕ) (p : ℕ → Fin J → ℝ) (u : Fin J → EReal) (S : Finset ℝ),
          StrictMono j ∧ (∀ k, (P (j k) : Set ℝ) ⊆ range (p k)) ∧
          Tendsto (fun k i => (p k i : EReal)) atTop (𝓝 u) ∧
          (∀ a : ℝ, a ∈ S ↔ (a : EReal) ∈ range u) ∧ S.card ≤ J ∧ R.UsesP μ S

/-- The optimized physical infimum controls the cost of a finite-list invariant competitor.
No uniqueness, optimality or common state distribution is imposed on the competitor. -/
def listOccupationGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ J : ℕ, 1 ≤ J → ∀ ξ : R.Stock L, R.Valid ξ →
    R.gJ h J ξ ≤ ENNReal.ofReal (R.receipt L h (R.edge L)) ∧
    ∃ (μ : Measure (R.Pair L)) (S : Finset ℝ), R.FiniteLaw μ ∧
      R.lawCost h μ ≤ R.gJ h J ξ ∧ S.card ≤ J ∧ R.UsesP μ S ∧
      (R.targets h μ).support ⊆ (fun p => R.U h - p) '' (S : Set ℝ)

end OWMR.Retail
