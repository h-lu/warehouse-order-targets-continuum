module

public import Obligations.Value

/-! Compact states and threshold decisions in §4.1–4.2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Maximum possible aggregate demand in L dates. -/
def LA (L : ℕ+) : ℝ := ((L : ℕ) : ℝ) * R.total

/-- Choice of the retail bound in (4.3). -/
def LargeBox (L : ℕ+) (pbar : ℝ) (M : ℝ → ℝ) (R₀ : ℝ) : Prop :=
  max (M (pbar + R.LA L)) (pbar + R.LA L) + R.total < R₀

/-- Compact box (4.3). -/
def compactStates (L : ℕ+) (pbar R₀ : ℝ) : Set (R.State L) :=
  {s | R.Reduced s ∧ -R.LA L ≤ R.back s ∧
    (∀ j, s.2 j ≤ pbar + (((L : ℕ) : ℝ) - (j.val : ℝ)) * R.total) ∧ ∀ i, s.1 i ≤ R₀}

/-- For δ = 0 this is (4.5). The general band is (4.6). -/
def band (L : ℕ+) (pbar R₀ δ : ℝ) : Set (R.State L) :=
  {s ∈ R.compactStates L pbar R₀ |
    (∀ j, s.2 j ≤ R.d - (j.val : ℝ) * R.total + δ) ∧
      ∀ i, R.front s - δ ≤ s.1 i}

/-- No measurability or tie breaking is required on this deterministic trajectory. -/
def MinimizingPath (h c : ℝ) (V : R.State L → ℝ) (u : R.Process L) : Prop :=
  ∀ t, (u t).2 ∈ R.box ∧ R.Reduced (u t).1.1 ∧
    R.Optimal h c V (u t).1.1 (u t).1.2 ∧
    (u (t+1)).1.1 = R.nextState (u t).1.1 (u t).1.2 (u t).2

/-- Invariance for every minimizing decision and almost sure entry from any reduced start. -/
def compactStatesGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates →
    ∀ (c : ℝ) (V : R.State L → ℝ) pbar M S K R₀,
      R.Equation h c V pbar M S K → R.LargeBox L pbar M R₀ →
      let X := R.compactStates L pbar R₀
      IsCompact X ∧ X.Nonempty ∧
      (∀ s ∈ X, ∀ a, R.Optimal h c V s a → ∀ D ∈ R.box, R.nextState s a D ∈ X) ∧
      (∀ Q : Measure (R.Process L), R.Lawful Q → (∀ᵐ u ∂Q, R.MinimizingPath h c V u) →
        ∀ᵐ u ∂Q, ∀ᶠ t in atTop, (u t).1.1 ∈ X) ∧
      ∀ μ : Measure (R.Pair L), R.FiniteLaw μ → R.lawCost h μ = ENNReal.ofReal c →
        μ.fst.support ⊆ X

/-- A two-sided neighborhood, including h_L, inside the open rate range. -/
def Around (L : ℕ+) (P : ℝ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ 0 < R.threshold L - ε ∧ R.threshold L + ε < R.Hmin ∧
    ∀ h : ℝ, |h - R.threshold L| < ε → P h

/-- Formula (4.4) in the interval where the static split is unique. -/
def staticSplit (h b : ℝ) : R.Vec :=
  fun i => R.u i h - R.u i (deriv R.G (R.U h - max b 0))

/-- Interior and 1-Lipschitz properties near the critical rate. -/
def staticGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → ∃ δ : ℝ, 0 < δ ∧ R.Around L fun h =>
    (∀ b ≤ R.d + δ,
      R.Split h b (R.staticSplit h b) ∧ (∀ v, R.Split h b v → v = R.staticSplit h b) ∧
      (b ≤ 0 → R.staticSplit h b = 0) ∧
      (0 < b → ∀ i, R.staticSplit h b i ∈ Ioo 0 (R.u i h)) ∧
      ContinuousAt (fun x : ℝ × ℝ => R.staticSplit x.1 x.2) (h,b)) ∧
    ∀ i, MonotoneOn (fun b => R.staticSplit h b i) (Iic (R.d + δ)) ∧
      ∀ x ≤ R.d + δ, ∀ y ≤ R.d + δ, |R.staticSplit h x i - R.staticSplit h y i| ≤ |x-y|

/-- Threshold order, including transients. -/
def boundaryP (s : R.State L) : ℝ := min (R.back s) (R.edge L)

/-- The j-th expected excess receipt cost in the waiting problem. -/
def delayCost (L : ℕ+) (x : ℝ) (j : ℕ) : ℝ :=
  let H := R.receipt L (R.threshold L)
  ∫ w, H (min (R.edge L) (x + R.X j w)) - H (R.edge L) ∂R.words j

/-- Waiting cost ψ in Lemma 4.2. -/
def waitCost (L : ℕ+) (x : ℝ) : ℝ := ∑' j, R.delayCost L x j

/-- A relative value built from the finite dispatch problem plus the waiting cost. -/
def boundaryValue (F : ℕ → R.State L → ℝ) (s : R.State L) : ℝ :=
  F L s + R.waitCost L (R.back s)

/-- The scalar recursion with a unique order and locally uniform geometric tails. -/
def waitingGoal : Prop :=
  ∀ L : ℕ+, R.Interior L →
    let ψ := R.waitCost L
    let H := R.receipt L (R.threshold L)
    (∀ B : ℝ, ∃ K θ : ℝ, 0 ≤ K ∧ θ ∈ Ico 0 1 ∧
      ∀ x : ℝ, |x| ≤ B → ∀ j : ℕ, R.delayCost L x j ∈ Icc 0 (K * θ^j)) ∧
    Continuous ψ ∧ Antitone ψ ∧ (∀ x ≥ R.edge L, ψ x = 0) ∧
    ∀ x : ℝ, Summable (R.delayCost L x) ∧
      ∀ p ≤ x,
        let y := H p - H (R.edge L) + ∫ D, ψ (p + ∑ i, D i) ∂R.day
        ψ x ≤ y ∧ (ψ x = y ↔ p = min x (R.edge L))

/-- Bellman comparison on a compact set uses only actions keeping every successor there. -/
def RestrictedEquation (h c : ℝ) (V : R.State L → ℝ) (X : Set (R.State L)) : Prop :=
  ContinuousOn V X ∧ ∀ s ∈ X,
    (∀ a, R.Allowed s a → (∀ D ∈ R.box, R.nextState s a D ∈ X) →
      c + V s ≤ R.objective h V s a) ∧
    ∃ a, R.Optimal h c V s a ∧ ∀ D ∈ R.box, R.nextState s a D ∈ X

/-- Explicit threshold equation on the whole reduced domain. On the common compact
set the solution is unique up to a constant for the restricted equation. -/
def boundaryValueGoal : Prop :=
  ∀ L : ℕ+, R.Interior L →
    let h := R.threshold L
    let c := R.receipt L h (R.edge L)
    ∀ F : ℕ → R.State L → ℝ, R.FiniteValues h 1 F →
      let V := R.boundaryValue F
      ContinuousOn V {s | R.Reduced s} ∧ R.Bellman h c V ∧
      (∀ s, R.Reduced s → ∀ a, R.Optimal h c V s a → a.2 = R.boundaryP s) ∧
      ∀ pbar R₀ : ℝ, 0 < pbar → pbar + R.LA L + R.total < R₀ →
        let X := R.compactStates L pbar R₀
        (∀ s ∈ X, ∀ a, R.Optimal h c V s a → ∀ D ∈ R.box, R.nextState s a D ∈ X) ∧
        (∀ s ∈ R.band L pbar R₀ 0, ∀ a, R.Optimal h c V s a →
          a.1 = R.staticSplit h (R.front s)) ∧
        ∀ c' V', R.RestrictedEquation h c' V' X →
          c' = c ∧ ∃ k : ℝ, ∀ s ∈ X, V' s = V s + k

/-- Lemma 4.2. The family is supplied by valueGoal on an interval around the threshold.
No density hypothesis or selection convention for the converging minimizers is used. -/
def limitingGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → ∀ (I : Set ℝ), R.RateRange I → R.threshold L ∈ interior I →
    ∀ (g : ℝ → ℝ) (V : ℝ → R.State L → ℝ) pbar M S K R₀,
      R.Family I g V pbar M S K → R.LargeBox L pbar M R₀ →
      let X := R.compactStates L pbar R₀
      (∀ ε : ℝ, 0 < ε → R.Around L fun h =>
        h ∈ I ∧ ∀ s ∈ X, ∀ a, R.Optimal h (g h) (V h) s a → |a.2 - R.boundaryP s| < ε) ∧
      ∀ (h : ℕ → ℝ) (s : ℕ → R.State L) (a : ℕ → R.Action) (x : R.State L),
        (∀ j, h j ∈ I ∧ s j ∈ X ∧ R.Optimal (h j) (g (h j)) (V (h j)) (s j) (a j)) →
        Tendsto h atTop (𝓝 (R.threshold L)) → Tendsto s atTop (𝓝 x) →
        x ∈ R.band L pbar R₀ 0 →
        Tendsto (fun j => (a j).1) atTop (𝓝 (R.staticSplit (R.threshold L) (R.front x)))

end OWMR.Retail
