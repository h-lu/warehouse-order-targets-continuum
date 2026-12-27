module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProductMeasure

/-!
# From one warehouse order target to a continuum

Haibo Lu, article §§2–4 and Appendix A, and the separate lead-time supplement.
The four claims at the end share one inventory model. Time starts at zero.
All stock and action coordinates are real. Probability spaces carry the indicated
product σ-algebras, with the Borel structures on finite-dimensional spaces.
The extended nonnegative reals retain infinite expected losses.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR

/-- An arbitrary source of auxiliary randomness. One draw can encode a whole random tape. -/
structure Seed where
  Ω : Type
  [space : MeasurableSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]

attribute [instance] Seed.space Seed.prob

/-- Current observed state and every past (state, action, demand) triple, oldest first. -/
abbrev History (S C D : Type) (t : ℕ) := S × (Fin t → S × C × D)

/-- Both decisions can depend jointly on time, the complete observation history and the seed. -/
structure Rule (Z : Seed) (S C D : Type)
    [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace D] where
  choose : (t : ℕ) → Z.Ω × History S C D t → C
  measurable : ∀ t, Measurable (choose t)

section Dynamics
variable {S C D : Type} [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace D]
  {Z : Seed} (step : S → C → D → S) (ξ : S) (π : Rule Z S C D) (ω : Z.Ω × (ℕ → D))

/-- Only after choosing at t do we read demand t, update stock and append the triple. -/
def history : (t : ℕ) → History S C D t
  | 0 => (ξ, Fin.elim0)
  | t + 1 =>
    let H := history t
    let a := π.choose t (ω.1, H)
    (step H.1 a (ω.2 t), Fin.snoc H.2 (H.1, a, ω.2 t))

/-- The state and actual decision before observing demand t. -/
def play (t : ℕ) : S × C :=
  let H := history step ξ π ω t
  (H.1, π.choose t (ω.1, H))
end Dynamics

/-- Limsup of expected total charge per date. Time zero has no effect on the filter. -/
def upperAverage (N : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limsup (fun T : ℕ => N T / (T : ℝ≥0∞)) atTop

/-- Fixed retail data only. The positive integer supplier lead L and holding rate h vary separately. -/
structure Retail where
  n : ℕ
  two : 2 ≤ n
  lead : Fin n → ℕ+
  A : Fin n → ℝ
  H : Fin n → ℝ
  P : Fin n → ℝ
  positive : ∀ i, 0 < A i ∧ 0 < H i ∧ 0 < P i
  demand : Fin n → ProbabilityMeasure ℝ
  atomless : ∀ i, NoAtoms (demand i : Measure ℝ)
  full : ∀ i, (demand i : Measure ℝ).support = Icc 0 (A i)

namespace Retail
variable (R : Retail)

/-- One coordinate per retailer. -/
abbrev Vec := Fin R.n → ℝ

/-- Independent demands within a date. -/
def day : Measure R.Vec := Measure.pi fun i => (R.demand i : Measure ℝ)

/-- Normalization inherited from the marginal probabilities. -/
instance dayProb : IsProbabilityMeasure R.day := by unfold day; infer_instance

/-- A finite word of t independent daily vectors, including the empty word. -/
def words (t : ℕ) : Measure (Fin t → R.Vec) := Measure.pi fun _ => R.day

/-- Infinite iid stream. -/
def stream : Measure (ℕ → R.Vec) := Measure.infinitePi fun _ => R.day

/-- The entire random tape is independent of the entire demand sequence. -/
def experiment (Z : Seed) : Measure (Z.Ω × (ℕ → R.Vec)) := Z.law.prod R.stream

/-- Admissible demand vectors, including endpoints. -/
def box : Set R.Vec := Icc 0 R.A

/-- Largest daily total A. -/
def total : ℝ := ∑ i, R.A i

/-- Smallest demand endpoint. -/
def d : ℝ := sInf (range R.A)

/-- Smallest retail holding rate. -/
def Hmin : ℝ := sInf (range R.H)

/-- Smallest backlog penalty. -/
def Pmin : ℝ := sInf (range R.P)

/-- Allowed warehouse holding rates, including the upper endpoint. -/
def rates : Set ℝ := Ioc 0 R.Hmin

/-- Positive and negative inventory charges at retailer i. -/
def loss (i : Fin R.n) (z : ℝ) : ℝ := R.H i * max z 0 + R.P i * max (-z) 0

/-- Law of the sum Yᵢ over the dispatch date and the following ℓᵢ dates. -/
def retailLaw (i : Fin R.n) : Measure ℝ :=
  (R.words ((R.lead i : ℕ) + 1)).map fun w => ∑ t, w t i

/-- Upper endpoint of Yᵢ. -/
def endpoint (i : Fin R.n) : ℝ := (((R.lead i : ℕ) : ℝ) + 1) * R.A i

/-- Retail distribution function on the real line. -/
def F (i : Fin R.n) (x : ℝ) : ℝ := (R.retailLaw i).real (Iic x)

/-- Expected shifted retail charge Gᵢ. -/
def Gi (i : Fin R.n) (y : ℝ) : ℝ := ∫ z, R.loss i (y - z) ∂R.retailLaw i

/-- Quantile at a common marginal price, restricted to the closed support even at probability 0. -/
def u (i : Fin R.n) (l : ℝ) : ℝ :=
  sInf {x ∈ Icc 0 (R.endpoint i) | (R.P i + l) / (R.P i + R.H i) ≤ R.F i x}

/-- Aggregate reference retail position at marginal price l. -/
def U (l : ℝ) : ℝ := ∑ i, R.u i l

/-- Pooled loss (2.11). Attainment, differentiability and the marginal identities are obligations. -/
def G (y : ℝ) : ℝ :=
  sInf {c | ∃ x : R.Vec, (∑ i, x i) = y ∧ c = ∑ i, R.Gi i (x i)}

/-- Aggregate demand over L dates. -/
def X (L : ℕ) (w : Fin L → R.Vec) : ℝ := ∑ t, ∑ i, w t i

/-- Order coordinate a₀ at the balance boundary. -/
def edge (L : ℕ) : ℝ := R.d - (L : ℝ) * R.total

/-- Shortfall from maximal total demand over L dates, as in supplement (1). -/
def T (L : ℕ) (w : Fin L → R.Vec) : ℝ := ∑ t, (R.total - ∑ i, w t i)

/-- Positive part of a₀ + X_L in (2.13), equivalently the positive part of d − T_L. -/
def Z (L : ℕ) (w : Fin L → R.Vec) : ℝ := max (R.edge L + R.X L w) 0

/-- Expected marginal in (2.14), using the actual derivative of the pooled infimum. -/
def B (L : ℕ) (h : ℝ) : ℝ := ∫ w, deriv R.G (R.U h - R.Z L w) ∂R.words L

/-- The defining set of admissible rates. -/
def cutoffSet (L : ℕ) : Set ℝ := {h ∈ R.rates | R.B L h ≤ 0}

/-- Critical rate h_L. No root or endpoint assumption is made. -/
def threshold (L : ℕ) : ℝ := sSup (R.cutoffSet L)

/-- Both strict hypotheses (2.15), evaluated at the boundary. -/
def Interior (L : ℕ) : Prop :=
  R.threshold L < R.Hmin ∧ -R.Pmin < deriv R.G (R.U (R.threshold L) - R.d)

/-! ## Physical inventory and the policy infima -/

/-- Pipeline index j represents goods due in j+1 dates. A unit lead has an empty pipeline. -/
abbrev Pipe (l : ℕ+) := Fin ((l : ℕ) - 1) → ℝ

/-- Quantity due next after appending a new flow at the far end. -/
def due {l : ℕ+} (a : Pipe l) (q : ℝ) : ℝ := Fin.snoc (α := fun _ => ℝ) a q 0

/-- The remaining pipeline after the earliest receipt arrives. -/
def advance {l : ℕ+} (a : Pipe l) (q : ℝ) : Pipe l := Fin.tail (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) a q)

/-- Stock after due receipts. The four coordinates are w, I, warehouse pipe and retail pipes. -/
abbrev Stock (L : ℕ+) :=
  ℝ × R.Vec × Pipe L × ((i : Fin R.n) → Pipe (R.lead i))

/-- Order quantity q and dispatch vector σ. -/
abbrev Flow := ℝ × R.Vec

/-- Physical history policies, with arbitrary memory in both controls. -/
abbrev Policy (L : ℕ+) (z : Seed) := Rule z (R.Stock L) R.Flow R.Vec

variable {L : ℕ+} {z : Seed}

/-- All finite physical states. Net inventories may have either sign. -/
def Valid (s : R.Stock L) : Prop := 0 ≤ s.1 ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2

/-- Retail positions before dispatch (2.1). -/
def x (s : R.Stock L) : R.Vec := fun i => s.2.1 i + ∑ j, s.2.2.2 i j

/-- Total echelon position before ordering (2.1). -/
def E (s : R.Stock L) : ℝ := s.1 + (∑ j, s.2.2.1 j) + ∑ i, R.x s i

/-- Postdispatch retail positions. -/
def y (s : R.Stock L) (a : R.Flow) : R.Vec := R.x s + a.2

/-- Physical warehouse residual. Today's new order cannot be used here. -/
def W (s : R.Stock L) (a : R.Flow) : ℝ := s.1 - ∑ i, a.2 i

/-- Feasibility (2.2). There is no bound on purchase size. -/
def Feasible (s : R.Stock L) (a : R.Flow) : Prop :=
  0 ≤ a.1 ∧ 0 ≤ a.2 ∧ 0 ≤ R.W s a

/-- Demand is deducted from net inventory, then newly due supplies arrive before the next choice. -/
def step (s : R.Stock L) (a : R.Flow) (D : R.Vec) : R.Stock L :=
  (R.W s a + due s.2.2.1 a.1,
   fun i => s.2.1 i - D i + due (s.2.2.2 i) (a.2 i),
   advance s.2.2.1 a.1, fun i => advance (s.2.2.2 i) (a.2 i))

/-- Original charge on the actual date. Backlogs use the negative part, with no transit charge. -/
def charge (h : ℝ) (s : R.Stock L) (a : R.Flow) (D : R.Vec) : ℝ :=
  h * R.W s a + ∑ i, R.loss i (s.2.1 i - D i)

/-- Shifted charge C on the dispatch date (2.3). -/
def shifted (h : ℝ) (s : R.Stock L) (a : R.Flow) : ℝ :=
  h * R.W s a + ∑ i, R.Gi i (R.y s a i)

/-- Physical pre-demand state and action along a path. -/
def run (ξ : R.Stock L) (π : R.Policy L z) := play R.step ξ π

/-- N_T in physical time. No integrability condition is imposed on the competitor. -/
def N (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) (T : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range T,
    ENNReal.ofReal (R.charge h (R.run ξ π ω t).1 (R.run ξ π ω t).2 (ω.2 t)) ∂R.experiment z

/-- Feasibility and membership at every positive order along the realized history.
The permitted set is fixed before the random experiment. Every skip is free. -/
def Admissible (targets : Set ℝ) (ξ : R.Stock L) (π : R.Policy L z) : Prop :=
  ∀ᵐ ω ∂R.experiment z, ∀ t,
    let sa := R.run ξ π ω t
    R.Feasible sa.1 sa.2 ∧ (0 < sa.2.1 → R.E sa.1 + sa.2.1 ∈ targets)

/-- Strong pointwise version of admissibility on all histories at a valid current state. -/
def Safe (targets : Set ℝ) (π : R.Policy L z) : Prop :=
  ∀ t u H, R.Valid H.1 →
    let a := π.choose t (u, H)
    R.Feasible H.1 a ∧ (0 < a.1 → R.E H.1 + a.1 ∈ targets)

/-- Physical infimum for a given permitted set, including all auxiliary spaces and rules. -/
def value (h : ℝ) (ξ : R.Stock L) (targets : Set ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ (z : Seed) (π : R.Policy L z),
    R.Admissible targets ξ π ∧ upperAverage (R.N h ξ π) = v}

/-- Unrestricted infimum at ξ. -/
def g (h : ℝ) (ξ : R.Stock L) : ℝ≥0∞ := R.value h ξ univ

/-- Optimized list infimum (Definition 2.1), with one time-independent set per policy. -/
def gJ (h : ℝ) (J : ℕ) (ξ : R.Stock L) : ℝ≥0∞ :=
  sInf {v | ∃ levels : Finset ℝ, levels.card ≤ J ∧ R.value h ξ (levels : Set ℝ) = v}

/-- A finite, nonnegative unrestricted optimum common to all valid starts. -/
def Gain (L : ℕ+) (h c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ ξ : R.Stock L, R.Valid ξ → R.g h ξ = ENNReal.ofReal c

/-- One policy including its dispatch rule works from every start.
It orders to S whenever below S. A singleton list alone still allows a skip. -/
def BaseStock (L : ℕ+) (h S c : ℝ) : Prop :=
  ∃ (z : Seed) (π : R.Policy L z), R.Safe {S} π ∧
    (∀ t u H, R.Valid H.1 → (π.choose t (u, H)).1 = max (S - R.E H.1) 0) ∧
    ∀ ξ : R.Stock L, R.Valid ξ → upperAverage (R.N h ξ π) = ENNReal.ofReal c

/-! ## Deficits, physical caps and the balance relaxation -/

/-- Ambient (r,b) coordinates, with b indexed from 0 to L−1. -/
abbrev State (L : ℕ+) := R.Vec × (Fin (L : ℕ) → ℝ)

/-- Postdispatch deficits v and postorder coordinate p. -/
abbrev Action := R.Vec × ℝ

/-- Ambient state-action space, before imposing any sign conditions. -/
abbrev Pair (L : ℕ+) := R.State L × R.Action

/-- Most immediate warehouse coordinate b₀. -/
def front (s : R.State L) : ℝ := s.2 ⟨0, L.pos⟩

/-- Coordinate b_{L−1}, the upper bound on p, also for L=1. -/
def back (s : R.State L) : ℝ := s.2 ⟨(L : ℕ) - 1, Nat.sub_lt L.pos Nat.zero_lt_one⟩

/-- State transformation (2.6). Pipeline index k contributes exactly for k+1 ≤ j. -/
def project (h : ℝ) (s : R.Stock L) : R.State L :=
  let r : R.Vec := fun i => R.u i h - R.x s i
  (r, fun j => (∑ i, r i) - s.1 -
    ∑ k : Fin ((L : ℕ) - 1), if k.val < j.val then s.2.2.1 k else 0)

/-- Action transformation at the actual physical state. -/
def encode (h : ℝ) (s : R.Stock L) (a : R.Flow) : R.Action :=
  ((R.project h s).1 - a.2, R.back (R.project h s) - a.1)

/-- Order quantity in deficit coordinates. -/
def order (s : R.State L) (a : R.Action) : ℝ := R.back s - a.2

/-- Actual physical flows. Conversion leaves existing pipelines in place. -/
def decode (s : R.State L) (a : R.Action) : R.Flow := (R.order s a, s.1 - a.1)

/-- Stock constraints before the reduction, allowing signed retail deficits. -/
def PhysicalState (s : R.State L) : Prop :=
  R.front s ≤ ∑ i, s.1 i ∧ Antitone s.2

/-- Uncapped balance relaxation. Only total residual and purchase nonnegativity remain. -/
def Free (s : R.State L) (a : R.Action) : Prop :=
  R.front s ≤ ∑ i, a.1 i ∧ a.2 ≤ R.back s

/-- Irreversible physical dispatches enforce v ≤ r even for signed deficits. -/
def Capped (s : R.State L) (a : R.Action) : Prop := R.Free s a ∧ a.1 ≤ s.1

/-- Reduced states add r ≥ 0 to (2.7). The b coordinates need not be positive. -/
def Reduced (s : R.State L) : Prop := R.PhysicalState s ∧ 0 ≤ s.1

/-- Full reduced action graph at a reduced state. No artificial lower bound on p. -/
def Allowed (s : R.State L) (a : R.Action) : Prop := R.Capped s a ∧ 0 ≤ a.1

/-- Reduced update (2.8), shifting b left, appending p and adding total demand. -/
def nextState (s : R.State L) (a : R.Action) (D : R.Vec) : R.State L :=
  (a.1 + D, fun j =>
    (if hj : j.val + 1 < (L : ℕ) then s.2 ⟨j.val + 1, hj⟩ else a.2) + ∑ i, D i)

/-- Reference cost at the retail quantiles. -/
def refCost (h : ℝ) : ℝ := ∑ i, R.Gi i (R.u i h)

/-- Loss relative to the supporting line at the reference position. -/
def phi (h : ℝ) (i : Fin R.n) (v : ℝ) : ℝ :=
  R.Gi i (R.u i h - v) - R.Gi i (R.u i h) + h * v

/-- Shifted charge (2.9) as a function of the current total constraint and split. -/
def allocationCost (h b : ℝ) (v : R.Vec) : ℝ :=
  R.refCost h + (∑ i, R.phi h i (v i)) - h * b

/-- Stage cost in deficit coordinates. -/
def cost (h : ℝ) (s : R.State L) (a : R.Action) : ℝ :=
  R.allocationCost h (R.front s) a.1

/-- Infimum over arbitrary real splits with only the total lower bound, §3. -/
def m (h b : ℝ) : ℝ :=
  sInf {c | ∃ v : R.Vec, b ≤ ∑ i, v i ∧ c = R.allocationCost h b v}

/-- Relaxed expected charge R_h(a) on receipt of an order at coordinate a. -/
def receipt (L : ℕ) (h a : ℝ) : ℝ := ∫ w, R.m h (a + R.X L w) ∂R.words L

/-- The unique minimizing order coordinate, expressed relationally to require attainment. -/
def BestReceipt (L : ℕ) (h a : ℝ) : Prop :=
  ∀ x : ℝ, R.receipt L h a ≤ R.receipt L h x ∧
    (R.receipt L h x = R.receipt L h a → x = a)

/-- Policies seeing all deficit states and past actions and demands. -/
abbrev Plan (L : ℕ+) (z : Seed) := Rule z (R.State L) R.Action R.Vec

/-- Actual state-action process for such a plan. -/
def path (s : R.State L) (π : R.Plan L z) := play R.nextState s π

/-- Along the path, the given state and action constraints hold at every date. -/
def Follows (S : R.State L → Prop) (C : R.State L → R.Action → Prop)
    (s : R.State L) (π : R.Plan L z) : Prop :=
  ∀ᵐ ω ∂R.experiment z, ∀ t,
    let sa := R.path s π ω t
    S sa.1 ∧ C sa.1 sa.2

/-- Expected shifted cost through T decisions, also usable for the relaxation. -/
def planTotal (h : ℝ) (s : R.State L) (π : R.Plan L z) (T : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range T,
    ENNReal.ofReal (R.cost h (R.path s π ω t).1 (R.path s π ω t).2) ∂R.experiment z

/-- Dynamic balance value without individual shipment caps, separate from the physical infimum. -/
def relaxed (h : ℝ) (s : R.State L) : ℝ≥0∞ :=
  sInf {v | ∃ (z : Seed) (π : R.Plan L z), R.Follows R.PhysicalState R.Free s π ∧
      upperAverage (R.planTotal h s π) = v}

/-! ## Stationary laws and the constructed average-cost equation -/

/-- Invariance (Definition 2.2) uses the product with fresh independent demand. -/
def Invariant (μ : Measure (R.Pair L)) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ sa ∂μ, R.Reduced sa.1 ∧ R.Allowed sa.1 sa.2) ∧
  (μ.prod R.day).map (fun z => R.nextState z.1.1 z.1.2 z.2) = μ.fst

/-- Finite first moment of the full pair under its finite-dimensional product norm. -/
def FiniteLaw (μ : Measure (R.Pair L)) : Prop :=
  R.Invariant μ ∧ Integrable (fun sa => ‖sa‖) μ

/-- Integrated stage cost, retaining the possibility of an infinite value. -/
def lawCost (h : ℝ) (μ : Measure (R.Pair L)) : ℝ≥0∞ :=
  ∫⁻ sa, ENNReal.ofReal (R.cost h sa.1 sa.2) ∂μ

/-- Minimize among all finite-first-moment invariant joint laws. -/
def Minimizes (h : ℝ) (μ : Measure (R.Pair L)) : Prop :=
  R.FiniteLaw μ ∧ ∀ ν : Measure (R.Pair L), R.FiniteLaw ν → R.lawCost h μ ≤ R.lawCost h ν

/-- Unnormalized target measure. Restrict to positive purchases before projecting to U−p. -/
def targets (h : ℝ) (μ : Measure (R.Pair L)) : Measure ℝ :=
  (μ.restrict {sa | 0 < R.order sa.1 sa.2}).map fun sa => R.U h - sa.2.2

/-- Discounted expected total with arbitrary history-dependent controls. -/
def discounted (h β : ℝ) (s : R.State L) (π : R.Plan L z) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (β ^ t * R.cost h
    (R.path s π ω t).1 (R.path s π ω t).2) ∂R.experiment z

/-- Discounted infimum in the reduced model, with all actions in (2.7) allowed. -/
def discountValue (h β : ℝ) (s : R.State L) : ℝ≥0∞ :=
  sInf {v | ∃ (z : Seed) (π : R.Plan L z),
    R.Follows R.Reduced R.Allowed s π ∧ R.discounted h β s π = v}

/-- Appendix A.2 construction. No infinite discounted value is converted to a real.
V is a subsequential limit after subtracting the infimum, uniformly on bounded sets. -/
def DiscountLimit (h c : ℝ) (V : R.State L → ℝ) : Prop :=
  ∃ (β : ℕ → ℝ) (v : ℕ → R.State L → ℝ) (m : ℕ → ℝ),
    StrictMono β ∧ (∀ n, β n ∈ Ico (1/2) 1) ∧ Tendsto β atTop (𝓝 1) ∧
    (∀ n s, R.Reduced s → 0 ≤ v n s ∧
      R.discountValue h (β n) s = ENNReal.ofReal (v n s)) ∧
    (∀ n, IsGLB (v n '' {s | R.Reduced s}) (m n)) ∧
    Tendsto (fun n => (1 - β n) * m n) atTop (𝓝 c) ∧
    ∀ B ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s, R.Reduced s → ‖s‖ ≤ B →
      |v n s - m n - V s| < ε

/-- Right side of (4.1) before minimization. -/
def objective (h : ℝ) (V : R.State L → ℝ) (s : R.State L) (a : R.Action) : ℝ :=
  R.cost h s a + ∫ D, V (R.nextState s a D) ∂R.day

/-- Feasible actions attaining equality in (4.1) at a reduced state. -/
def Optimal (h c : ℝ) (V : R.State L → ℝ) (s : R.State L) (a : R.Action) : Prop :=
  R.Allowed s a ∧ c + V s = R.objective h V s a

/-- A measurable minimizing selector on the entire reduced domain. -/
def Selector (h c : ℝ) (V : R.State L → ℝ) (f : R.State L → R.Action) : Prop :=
  Measurable f ∧ ∀ s, R.Reduced s → R.Optimal h c V s (f s)

/-- The Bellman inequality for every action, with genuine expectations and an attaining selector. -/
def Bellman (h c : ℝ) (V : R.State L → ℝ) : Prop :=
  (∀ s, R.Reduced s → ∀ a, R.Allowed s a →
    Integrable (fun D => V (R.nextState s a D)) R.day ∧ c + V s ≤ R.objective h V s a) ∧
  ∃ f, R.Selector h c V f

/-- A relative value as constructed in Appendix A, with the regularity of Lemma 4.1. -/
def Constructed (h c : ℝ) (V : R.State L → ℝ) : Prop :=
  R.DiscountLimit h c V ∧ R.Bellman h c V ∧
  (∀ s, R.Reduced s → 0 ≤ V s) ∧ ConvexOn ℝ {s | R.Reduced s} V ∧
  ∀ B : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ s t, R.Reduced s → R.Reduced t →
    ‖s‖ ≤ B → ‖t‖ ≤ B → |V s - V t| ≤ K * ‖s - t‖

/-- Uniqueness and continuity apply on the state support only.
The equation and its selector must exist, and the law must use the selector almost surely. -/
def SupportControl (h c : ℝ) (μ : Measure (R.Pair L)) : Prop :=
  ∃ (V : R.State L → ℝ) (f : R.State L → R.Action),
    R.Constructed h c V ∧ R.Selector h c V f ∧
    (∀ᵐ sa ∂μ, sa.2 = f sa.1) ∧ ContinuousOn f μ.fst.support ∧
    ∀ s ∈ μ.fst.support, R.Reduced s ∧ ∀ a, R.Optimal h c V s a ↔ a = f s

/-- All conclusions to the right in Theorem 2.3 for a *single* gain and joint law. -/
def RightConclusions (h c : ℝ) (μ : Measure (R.Pair L)) : Prop :=
  R.Gain L h c ∧ R.Minimizes h μ ∧ (∀ ν : Measure (R.Pair L), R.Minimizes h ν → ν = μ) ∧
  R.lawCost h μ = ENNReal.ofReal c ∧ R.SupportControl h c μ ∧
  (∃ a b : ℝ, a < b ∧ Icc a b ⊆ (R.targets h μ).support) ∧
  ∀ J : ℕ, 1 ≤ J → ∀ ξ : R.Stock L, R.Valid ξ →
    ENNReal.ofReal c < R.gJ h J ξ ∧ R.gJ h J ξ < ⊤

/-- Local right-hand assertions have one common width, strictly inside the allowed range. -/
def RightOf (L : ℕ) (claim : ℝ → Prop) : Prop :=
  ∃ η : ℝ, 0 < η ∧ R.threshold L + η < R.Hmin ∧
    ∀ h ∈ Ioo (R.threshold L) (R.threshold L + η), claim h

/-! ## Density hypotheses and the two asymptotic scales -/

/-- A nonnegative Borel density on s. Values outside s and any singular mass there are irrelevant. -/
def DensityOn (μ : Measure ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable (s.indicator f) ∧ (∀ x ∈ s, 0 ≤ f x) ∧
  μ.restrict s = (volume.restrict s).withDensity (fun x => ENNReal.ofReal (f x))

/-- The additional assumption in Theorem 2.4 includes both endpoints, with relative continuity. -/
def ClosedDensities : Prop :=
  ∀ i, ∃ f : ℝ → ℝ, DensityOn (R.demand i) (Icc 0 (R.A i)) f ∧
    ContinuousOn f (Icc 0 (R.A i)) ∧ ∀ x ∈ Icc 0 (R.A i), 0 < f x

/-- A genuine nonzero finite absolutely continuous submeasure of the target measure. -/
def HasAC (ν : Measure ℝ) : Prop :=
  ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ ≠ 0 ∧ σ ≤ ν ∧ σ ≪ volume

/-- Expected shortfall statistic in the supplement. -/
def EZ (L : ℕ) : ℝ := ∫ w, R.Z L w ∂R.words L

/-- Supplement (2) assumes local densities of the sums only, near their zero-price quantiles. -/
def LocalY (f : Fin R.n → ℝ → ℝ) : Prop :=
  ∀ i, ∃ δ : ℝ, 0 < δ ∧
    let s := Ioo (R.u i 0 - δ) (R.u i 0 + δ)
    DensityOn (R.retailLaw i) s (f i) ∧ ContinuousOn (f i) s ∧ ∀ x ∈ s, 0 < f i x

/-- The reciprocal of the sum of reciprocal retail slopes at zero price. -/
def kappa (f : Fin R.n → ℝ → ℝ) : ℝ :=
  (∑ i, ((R.H i + R.P i) * f i (R.u i 0))⁻¹)⁻¹

/-- Law of one retailer's shortfall Aᵢ−Dᵢ. -/
def shortfall (i : Fin R.n) : Measure ℝ :=
  (R.demand i : Measure ℝ).map fun x => R.A i - x

/-- Local density expansion on the positive side of zero, with arbitrary real linear coefficients. -/
def PowerTails (c p β : R.Vec) : Prop :=
  ∀ i, 0 < c i ∧ 0 < p i ∧
    ∃ (δ : ℝ) (r : ℝ → ℝ), 0 < δ ∧ Asymptotics.IsLittleO (𝓝[>] (0 : ℝ)) r id ∧
      DensityOn (R.shortfall i) (Ioo 0 δ)
        (fun x => c i * x ^ (p i - 1) * (1 + β i * x + r x))

/-- Bare simplex integral in Step 2 of the supplement. The exponent of d is real. -/
def simplexScale (c p : R.Vec) (L : ℕ) : ℝ :=
  let mass := (L : ℝ) * ∑ i, p i
  R.d ^ (mass + 1) / Real.Gamma (mass + 2) * (∏ i, c i * Real.Gamma (p i)) ^ L

/-- Full gamma equivalent (3), including the exponential correction. -/
def gammaScale (c p β : R.Vec) (L : ℕ) : ℝ :=
  R.simplexScale c p L * Real.exp (R.d / (∑ i, p i) * ∑ i, p i * β i)

end Retail

/-! ## Principal statements -/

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
  sorry

/-- Article Theorem 2.3. The left side includes the threshold unconditionally.
Both strict inequalities in (2.15) are needed only for the right-hand conclusions. -/
theorem theorem_2_3 :
  ∀ (R : Retail) (L : ℕ+),
    (∀ h ∈ Ioc 0 (R.threshold L),
      ∃ S c : ℝ, R.Gain L h c ∧ R.BaseStock L h S c) ∧
    (R.Interior L → R.RightOf L fun h =>
      ∃ (c : ℝ) (μ : Measure (R.Pair L)), R.RightConclusions h c μ) := by
  sorry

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
  sorry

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
  sorry

end OWMR
