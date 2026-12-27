module

public import Obligations.Occupation

/-! Discounted construction, uniform local estimates and Lemma 4.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Lower bound on p obtained by postponing the excess. -/
def floorP (s : R.State L) : ℝ :=
  min (R.back s) (-((L : ℕ) : ℝ) * R.total)

/-- Restricted action set for the auxiliary finite problems only. -/
def CompactChoice (s : R.State L) (a : R.Action) : Prop :=
  R.Allowed s a ∧ R.floorP s ≤ a.2

/-- A comparison on a single simulated trajectory uses its past and current decision. -/
def CausalChange (Q : Measure (R.Process L)) (F : R.Process L → R.Process L) : Prop :=
  Measurable F ∧ R.Lawful (Q.map F) ∧
  (∀ᵐ u ∂Q, ∀ t, (F u t).2 = (u t).2) ∧
  ∀ t, ∃ f, Measurable f ∧ ∀ᵐ u ∂Q, (F u t).1 = f (R.seen t u)

/-- Appendix A.1. Defer just the excess over the compact purchase bound.
No upper bound on purchases is required of the input law. -/
def postponementGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ Q : Measure (R.Process L), R.Lawful Q →
    ∀ t : ℕ, ∃ F, R.CausalChange Q F ∧ ∀ᵐ u ∂Q,
      let x := fun j => (u j).1
      let y := fun j => (F u j).1
      let d := max (R.floorP (x t).1 - (x t).2.2) 0
      (x t).1 = (y t).1 ∧ R.CompactChoice (y t).1 (y t).2 ∧
      ∀ j, (y j).2.1 = (x j).2.1 ∧ (y j).2.2 = (x j).2.2 + (if j = t then d else 0) ∧
        R.order (y j).1 (y j).2 = R.order (x j).1 (x j).2 -
          (if j = t then d else 0) + (if j = t+1 then d else 0) ∧
        R.cost h (y j).1 (y j).2 + (if j = t+(L : ℕ) then h*d else 0) =
          R.cost h (x j).1 (x j).2 ∧
        (j < t ∨ t+(L : ℕ) < j → y j = x j)

/-- Compact fibers and the ability to approximate any restricted decision along
a converging sequence of reduced states, including boundary states. -/
def compactChoiceGoal : Prop :=
  ∀ L : ℕ+, IsClosed {x : R.Pair L | R.Reduced x.1 ∧ R.CompactChoice x.1 x.2} ∧
    (∀ B : ℝ, ∃ M : ℝ, ∀ s : R.State L, R.Reduced s → ‖s‖ ≤ B →
      ∀ a, R.CompactChoice s a → ‖a‖ ≤ M) ∧
    ∀ s : R.State L, R.Reduced s →
      IsCompact {a | R.CompactChoice s a} ∧ (∃ a, R.CompactChoice s a) ∧
      ∀ a, R.CompactChoice s a → ∀ x : ℕ → R.State L, (∀ j, R.Reduced (x j)) →
        Tendsto x atTop (𝓝 s) →
        ∃ b : ℕ → R.Action, (∀ j, R.CompactChoice (x j) (b j)) ∧ Tendsto b atTop (𝓝 a)

/-- Discounted objective in (A.2). -/
def dp (h β : ℝ) (V : R.State L → ℝ) (s : R.State L) (a : R.Action) : ℝ :=
  R.cost h s a + β * ∫ D, V (R.nextState s a D) ∂R.day

/-- Actual cost over a finite number of steps. -/
def partialCost (h β : ℝ) (s : R.State L) (π : R.Plan L z) (T : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (β^t *
    R.cost h (R.path s π ω t).1 (R.path s π ω t).2) ∂R.experiment z

/-- Uniform coercivity and linear upper bound (A.1). -/
def growthGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ s : R.State L, R.Reduced s →
    ∀ a, R.Allowed s a →
      let γ := min h R.Pmin
      let W := (∑ i, a.1 i) - R.front s
      0 < γ ∧ 0 ≤ R.cost h s a ∧
      γ * |R.front s| ≤ γ * (W + ∑ i, a.1 i) ∧
      γ * (W + ∑ i, a.1 i) ≤ R.cost h s a + γ * R.U h ∧
      R.cost h s a ≤ R.refCost h + (∑ i, (R.P i + h) * a.1 i) + h * |R.front s|

/-- Measurable minimization by nested closed boxes on a locally bounded closed graph. -/
def selectorGoal : Prop :=
  ∀ (L : ℕ+) (G : Set (R.Pair L)) (F : R.Pair L → ℝ), IsClosed G →
    LowerSemicontinuousOn F G →
    (∀ B : ℝ, ∃ K : ℝ, ∀ sa ∈ G, ‖sa.1‖ ≤ B → ‖sa.2‖ ≤ K) →
    (∀ s, R.Reduced s → ∃ a, (s,a) ∈ G) →
    ∃ f : R.State L → R.Action, Measurable f ∧
      ∀ s, R.Reduced s → (s, f s) ∈ G ∧ ∀ a, (s,a) ∈ G → F (s,f s) ≤ F (s,a)

/-- Finite-horizon minima are over all plans. The attaining plan can obey the extra bound. -/
def FiniteValues (h β : ℝ) (V : ℕ → R.State L → ℝ) : Prop :=
  ∀ T, ContinuousOn (V T) {s | R.Reduced s} ∧
    ∀ s, R.Reduced s → 0 ≤ V T s ∧ V 0 s = 0 ∧
      (∀ (z : Seed) (π : R.Plan L z), R.Follows R.Reduced R.Allowed s π →
        ENNReal.ofReal (V T s) ≤ R.partialCost h β s π T) ∧
      (∃ (z : Seed) (π : R.Plan L z), R.Follows R.Reduced R.CompactChoice s π ∧
        R.partialCost h β s π T = ENNReal.ofReal (V T s)) ∧
      (∀ a, R.Allowed s a → V (T+1) s ≤ R.dp h β (V T) s a) ∧
      ∃ a, R.CompactChoice s a ∧ V (T+1) s = R.dp h β (V T) s a

/-- Finite recursion, including the undiscounted finite problem at the threshold. -/
def finiteValueGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ β ∈ Icc (1/2 : ℝ) 1,
    (∀ s : R.State L, R.Reduced s → IsCompact {a | R.CompactChoice s a}) ∧
    ∃ V : ℕ → R.State L → ℝ, R.FiniteValues h β V

/-- A stationary decision rule can be used on the path space without fixing a seed law. -/
def Uses (s : R.State L) (π : R.Plan L z) (f : R.State L → R.Action) : Prop :=
  ∀ᵐ ω ∂R.experiment z, ∀ t, (R.path s π ω t).2 = f (R.path s π ω t).1

/-- Value and actual minimizing policy at a fixed discount, with no restricted
action bound on the comparison side of the Bellman inequality. -/
def DiscountFacts (h β m : ℝ) (V : R.State L → ℝ) : Prop :=
  ConvexOn ℝ {s | R.Reduced s} V ∧ LowerSemicontinuousOn V {s | R.Reduced s} ∧
  (∀ B : ℝ, ∃ K : ℝ, ∀ s, R.Reduced s → ‖s‖ ≤ B → V s ≤ K) ∧
  IsGLB (V '' {s | R.Reduced s}) m ∧ 0 ≤ m ∧
  (∀ s, R.Reduced s →
    (∀ t, R.Reduced t → s.2 = t.2 → s.1 ≤ t.1 → V t ≤ V s) ∧
    0 ≤ V s ∧ R.discountValue h β s = ENNReal.ofReal (V s) ∧
    ∀ a, R.Allowed s a → Integrable (fun D => V (R.nextState s a D)) R.day ∧
      V s ≤ R.dp h β V s a) ∧
  ∃ f : R.State L → R.Action, Measurable f ∧ ∀ s, R.Reduced s →
    R.CompactChoice s (f s) ∧ V s = R.dp h β V s (f s) ∧
    ∃ (z : Seed) (π : R.Plan L z), R.Uses s π f ∧ R.Follows R.Reduced R.Allowed s π ∧
      R.discounted h β s π = ENNReal.ofReal (V s)

/-- Monotone finite limits and construction of discounted selectors. -/
def discountGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ β ∈ Ico (1/2 : ℝ) 1,
    ∃ (m : ℝ) (V : R.State L → ℝ) (F : ℕ → R.State L → ℝ),
      R.FiniteValues h β F ∧ R.DiscountFacts h β m V ∧
      ∀ s, R.Reduced s → Monotone (fun T => F T s) ∧
        Tendsto (fun T => F T s) atTop (𝓝 (V s))

/-- A single admissible rate or a compact subinterval of the open rate range. -/
def RateRange (I : Set ℝ) : Prop :=
  (∃ h ∈ R.rates, I = {h}) ∨ ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < R.Hmin ∧ I = Icc l u

/-- The span estimate (A.3) bounds only warehouse coordinates in its hypothesis.
The Lipschitz estimate uses both coordinates, including the boundary of feasibility. -/
def LocalBounds (S K : ℝ → ℝ) (V : R.State L → ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → 0 ≤ S B ∧ 0 ≤ K B ∧
    (∀ s, R.Reduced s → ‖s.2‖ ≤ B → V s ∈ Icc 0 (S B)) ∧
    ∀ s t, R.Reduced s → R.Reduced t → ‖s‖ ≤ B → ‖t‖ ≤ B →
      |V s - V t| ≤ K B * ‖s - t‖

/-- The bounds in (4.2), applied to every minimizing action. -/
def ActionBounds (pbar : ℝ) (M : ℝ → ℝ) (s : R.State L) (a : R.Action) : Prop :=
  R.floorP s ≤ a.2 ∧ a.2 ≤ pbar ∧ ∀ B : ℝ, ‖s.2‖ ≤ B → (∑ i, a.1 i) ≤ M B

/-- The span and action estimates precede the boundary Lipschitz comparison. In
particular the span hypothesis on s involves only its warehouse coordinates. -/
def discountBoundsGoal : Prop :=
  ∀ (L : ℕ+) (I : Set ℝ), R.RateRange I →
    ∃ (Γ pbar : ℝ) (S M : ℝ → ℝ), 0 < pbar ∧ 0 < Γ ∧
      ∀ h ∈ I, ∀ β ∈ Ico (1/2 : ℝ) 1, ∀ (m : ℝ) (V : R.State L → ℝ),
        R.DiscountFacts h β m V → (1-β)*m ≤ Γ ∧
        (∀ B : ℝ, 0 ≤ B → ∀ s, R.Reduced s → ‖s.2‖ ≤ B → V s - m ∈ Icc 0 (S B)) ∧
        ∀ s, R.Reduced s → ∀ a, R.Allowed s a → V s = R.dp h β V s a →
          R.ActionBounds pbar M s a

/-- Uniform bounds before taking the vanishing discount limit. -/
def spanGoal : Prop :=
  ∀ (L : ℕ+) (I : Set ℝ), R.RateRange I →
    ∃ (Γ pbar : ℝ) (S K M : ℝ → ℝ), 0 < pbar ∧ 0 < Γ ∧
      ∀ h ∈ I, ∀ β ∈ Ico (1/2 : ℝ) 1, ∀ (m : ℝ) (V : R.State L → ℝ),
        R.DiscountFacts h β m V → (1-β)*m ≤ Γ ∧ R.LocalBounds S K (fun s => V s - m) ∧
        ∀ s, R.Reduced s → ∀ a, R.Allowed s a → V s = R.dp h β V s a →
          R.ActionBounds pbar M s a

/-- Common-demand clipped policy in Appendix A.2. The time to agreement has
uniformly bounded expectation over the bounded set of starts. -/
def boundaryComparisonGoal : Prop :=
  ∀ (L : ℕ+) (I : Set ℝ), R.RateRange I → ∀ B : ℝ, 0 ≤ B →
    ∃ K : ℝ, 0 < K ∧ ∀ h ∈ I, ∀ β ∈ Ico (1/2 : ℝ) 1,
      ∀ (m : ℝ) (V : R.State L → ℝ), R.DiscountFacts h β m V →
      ∀ s t, R.Reduced s → R.Reduced t → ‖s‖ ≤ B → ‖t‖ ≤ B → ‖s-t‖ ≤ 1 →
      ∀ (z : Seed) (π : R.Plan L z), R.Follows R.Reduced R.Allowed s π →
        (∀ᵐ ω ∂R.experiment z, ∀ k, let sa := R.path s π ω k
                                    V sa.1 = R.dp h β V sa.1 sa.2) →
        ∃ (π' : R.Plan L z) (τ : z.Ω × (ℕ → R.Vec) → ℕ),
          R.Follows R.Reduced R.Allowed t π' ∧ Measurable τ ∧
          (∫⁻ ω, (τ ω : ℝ≥0∞) ∂R.experiment z) ≤ ENNReal.ofReal K ∧
          ∀ᵐ ω ∂R.experiment z, ∀ k,
            let x := R.path s π ω k
            let y := R.path t π' ω k
            let u := fun i => min (x.2.1 i) (y.1.1 i)
            y.2.2 = min x.2.2 (R.back y.1) ∧ u ≤ y.2.1 ∧
            (∑ i, y.2.1 i) = max (∑ i, u i) (R.front y.1) ∧
            |R.cost h x.1 x.2 - R.cost h y.1 y.2| ≤ K * ‖s-t‖ ∧ (τ ω ≤ k → x = y)

/-- Expected discounted slack on any invariant law of finite first moment, (A.4).
No integrability of the limiting relative value under this law is required. -/
def slackGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ μ : Measure (R.Pair L), R.FiniteLaw μ →
    R.lawCost h μ < ⊤ ∧ ∀ β ∈ Ico (1/2 : ℝ) 1, ∀ m V, R.DiscountFacts h β m V →
      let loss := fun sa : R.Pair L => R.dp h β V sa.1 sa.2 - V sa.1
      Integrable V μ.fst ∧ Integrable loss μ ∧ (∀ᵐ sa ∂μ, 0 ≤ loss sa) ∧
      (∫ sa, loss sa ∂μ) = (R.lawCost h μ).toReal - (1-β) * (∫ s, V s ∂μ.fst) ∧
      (∫ sa, loss sa ∂μ) ≤ (R.lawCost h μ).toReal - (1-β) * m

/-- Following a minimizing selector from an arbitrary reduced state. -/
def Attains (h c : ℝ) (V : R.State L → ℝ) (f : R.State L → R.Action) : Prop :=
  ∀ s, R.Reduced s →
    (∃ (z : Seed) (π : R.Plan L z), R.Uses s π f) ∧
    ∀ (z : Seed) (π : R.Plan L z), R.Uses s π f →
      R.Follows R.Reduced R.Allowed s π ∧
      (∃ K : ℝ, ∀ T : ℕ,
        let v := fun ω => V (R.path s π ω T).1
        Integrable v (R.experiment z) ∧ (∫ ω, v ω ∂R.experiment z) ≤ K ∧
        R.planTotal h s π T =
          ENNReal.ofReal ((T : ℝ) * c + V s - ∫ ω, v ω ∂R.experiment z)) ∧
      Tendsto (fun T : ℕ => R.planTotal h s π T / (T : ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal c))

/-- Construction first, without inserting the physical optimum or an invariant law
as a hypothesis. Estimates refer to this specific relative value. -/
def Equation (h c : ℝ) (V : R.State L → ℝ) (pbar : ℝ) (M S K : ℝ → ℝ) : Prop :=
  R.Constructed h c V ∧ 0 ≤ c ∧ 0 < pbar ∧ R.LocalBounds S K V ∧
  ∀ s, R.Reduced s → ∀ a, R.Optimal h c V s a → R.ActionBounds pbar M s a

/-- The compactness argument is uniform only on the indicated rate ranges. -/
def equationGoal : Prop :=
  ∀ (L : ℕ+) (I : Set ℝ), R.RateRange I →
    ∃ (pbar : ℝ) (M S K : ℝ → ℝ), ∀ h ∈ I,
      ∃ (c : ℝ) (V : R.State L → ℝ), R.Equation h c V pbar M S K

/-- From arbitrary physical stocks, wait out the old pipes and use p = 0 for L+1
dates before starting the minimizing selector. The trial gain c has yet to be identified. -/
def selectorEntryGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ c (V : R.State L → ℝ) pbar M S K,
    R.Equation h c V pbar M S K → ∀ f, R.Selector h c V f →
      R.Attains h c V f ∧ ∃ (z : Seed) (π : R.Policy L z), R.Safe univ π ∧
        ∀ ξ : R.Stock L, R.Valid ξ →
          upperAverage (R.N h ξ π) = ENNReal.ofReal c ∧
          ∃ τ, R.EntryDate z τ ∧
            (∫⁻ ω, ∑ j ∈ Finset.range (τ ω), ENNReal.ofReal
              (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2) ∂R.experiment z) < ⊤ ∧
            ∀ᵐ ω ∂R.experiment z,
              let u := R.transformed h ξ π ω
              let t := τ ω - ((L : ℕ)+1)
              t + (L : ℕ) + 1 = τ ω ∧ (∀ j < t, (R.run ξ π ω j).2 = 0) ∧
              R.Reduced (u t).1 ∧ 0 ≤ R.back (u t).1 ∧
              (R.run ξ π ω t).1.2.2.1 = 0 ∧ (R.run ξ π ω t).1.2.2.2 = 0 ∧
              (∀ j ∈ Finset.Ico t (τ ω), (u j).2.2 = 0 ∧ 0 ≤ (u j).2.1 ∧
                (∑ i, (u j).2.1 i) = max (R.front (u j).1) 0) ∧
              ‖(u (τ ω)).1‖ ≤ (((L : ℕ) : ℝ)+1) * R.total ∧
              ∀ j ≥ τ ω, R.Reduced (u j).1 ∧ (u j).2 = f (u j).1

/-- Consequences of the constructed equation in the physical and reduced systems. -/
def VerifiedValue (h c : ℝ) (V : R.State L → ℝ) : Prop :=
  R.Gain L h c ∧
  (∀ f, R.Selector h c V f → R.Attains h c V f) ∧
  (∀ ξ : R.Stock L, R.Valid ξ →
    (∃ (z : Seed) (π : R.Policy L z), R.Admissible univ ξ π ∧
      upperAverage (R.N h ξ π) = ENNReal.ofReal c) ∧
    ∀ (z : Seed) (π : R.Policy L z), R.Admissible univ ξ π →
      ENNReal.ofReal c ≤ lowerAverage (R.N h ξ π)) ∧
  (∀ (Q : ℕ → Measure (R.Process L)) (H : ℕ → ℕ),
    (∀ k, R.Lawful (Q k)) → Tendsto H atTop atTop →
    ENNReal.ofReal c ≤ liminf
      (fun k => R.processCost h (Q k) (H k) / (H k : ℝ≥0∞)) atTop) ∧
  (∃ μ : Measure (R.Pair L), R.FiniteLaw μ ∧ R.lawCost h μ = ENNReal.ofReal c) ∧
  ∀ μ : Measure (R.Pair L), R.FiniteLaw μ →
    ENNReal.ofReal c ≤ R.lawCost h μ ∧ R.lawCost h μ < ⊤ ∧
    (R.lawCost h μ = ENNReal.ofReal c → ∀ᵐ sa ∂μ, R.Optimal h c V sa.1 sa.2)

/-- Appendix A.2–A.3. The gain is identified after solving the equation. -/
def verificationGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ (c : ℝ) (V : R.State L → ℝ) pbar M S K,
    R.Equation h c V pbar M S K → R.VerifiedValue h c V

/-- A family as supplied by Lemma 4.1, used to compare rates in §4.2. -/
def Family (I : Set ℝ) (g : ℝ → ℝ) (V : ℝ → R.State L → ℝ)
    (pbar : ℝ) (M S K : ℝ → ℝ) : Prop :=
  ∀ h ∈ I, R.Equation h (g h) (V h) pbar M S K ∧ R.VerifiedValue h (g h) (V h)

/-- Full value lemma, including uniformity and the separate occupation conclusion. -/
def valueGoal : Prop :=
  R.physicalOccupationGoal ∧
  ∀ (L : ℕ+) (I : Set ℝ), R.RateRange I →
    ∃ (g : ℝ → ℝ) (V : ℝ → R.State L → ℝ) (pbar : ℝ) (M S K : ℝ → ℝ),
      R.Family I g V pbar M S K

end OWMR.Retail
