module

public import Obligations.Threshold

/-! Uniqueness on the band and a common finite demand history in §4.3. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Data to be constructed. No mathematical assertion is a field of this record. -/
structure Control (L : ℕ+) where
  c : ℝ
  V : R.State L → ℝ
  f : R.State L → R.Action
  pbar : ℝ
  M : ℝ → ℝ
  S : ℝ → ℝ
  K : ℝ → ℝ
  radius : ℝ
  δ : ℝ
  lo : R.Vec
  hi : R.Vec
  ρ : ℝ
  m : ℕ

/-- Open demand rectangle, with a strict inequality in every scalar component. -/
def openBox (lo hi : R.Vec) : Set R.Vec := {D | ∀ i, D i ∈ Ioo (lo i) (hi i)}

namespace Control
variable {R : Retail} (C : R.Control L)

/-- The common compact set. -/
def X := R.compactStates L C.pbar C.radius

/-- The region of unique actions. -/
def bandSet := R.band L C.pbar C.radius C.δ

/-- Repetition of draws in this rectangle yields the common state. -/
def U := R.openBox C.lo C.hi

/-- Quantity purchased. -/
def q (s : R.State L) : ℝ := R.order s (C.f s)

/-- One step of the selected recursion. -/
def update (s : R.State L) (D : R.Vec) := R.nextState s (C.f s) D

/-- State after t demand vectors. -/
def walk (s : R.State L) (D : ℕ → R.Vec) : ℕ → R.State L
  | 0 => s
  | t+1 => C.update (walk s D t) (D t)

/-- First t steps of a word. Only used at t ≤ n. -/
def after {n : ℕ} (s : R.State L) (w : Fin n → R.Vec) (t : ℕ) : R.State L :=
  C.walk s (fun j => if hj : j < n then w ⟨j,hj⟩ else 0) t

/-- The pre-demand pair and demand path for a deterministic minimizing selector. -/
def trajectory (s : R.State L) (D : ℕ → R.Vec) : R.Process L :=
  fun t => ((C.walk s D t, C.f (C.walk s D t)), D t)

end Control

/-- Equation and selector at the selected rate, using the compact estimates in §4.1. -/
def Prepared (h : ℝ) (C : R.Control L) : Prop :=
  h ∈ R.rates ∧ R.Equation h C.c C.V C.pbar C.M C.S C.K ∧
    R.VerifiedValue h C.c C.V ∧ R.Selector h C.c C.V C.f ∧
    R.LargeBox L C.pbar C.M C.radius

/-- The part of Lemma 4.3 giving entry and uniqueness, including the strict margin
on the postshipment retail positions and the order estimate on all of K. -/
def BandActions (h : ℝ) (C : R.Control L) : Prop :=
  0 < C.δ ∧ C.δ < R.total - R.d ∧ IsCompact C.bandSet ∧ C.bandSet.Nonempty ∧
  (∀ s ∈ C.X, ∀ a, R.Optimal h C.c C.V s a → |a.2 - R.boundaryP s| < C.δ) ∧
  (∀ u, R.MinimizingPath h C.c C.V u → (u 0).1.1 ∈ C.X →
     ∀ t ≥ (L : ℕ), (u t).1.1 ∈ C.bandSet) ∧
  (∀ s ∈ C.bandSet, R.Reduced s ∧
    (∀ a, R.Optimal h C.c C.V s a ↔ a = C.f s) ∧
    (∀ D ∈ R.box, C.update s D ∈ C.bandSet)) ∧
  ContinuousOn C.f C.bandSet ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ C.bandSet, ∀ i,
    R.u i h - (C.f s).1 i ∈ Icc ε (R.endpoint i - ε)

/-- Common state per word, strictly positive next order, and the one-step shipment
bound needed by the upper approximation. -/
def Reset (C : R.Control L) : Prop :=
  0 < C.ρ ∧ 0 < C.m ∧
  (∀ i, 2*C.ρ < C.lo i ∧ C.lo i < C.hi i ∧ C.hi i < R.A i) ∧
  3*C.δ < (∑ i, C.lo i) ∧ (∑ i, C.hi i) + 3*C.δ < R.total - R.d ∧
  0 < R.day C.U ∧
  (∀ s ∈ C.bandSet, ∀ D ∈ C.U, ∀ i,
    C.ρ < (R.decode (C.update s D) (C.f (C.update s D))).2 i) ∧
  ∀ w : Fin C.m → R.Vec, (∀ j, w j ∈ C.U) →
    ∃ x ∈ C.bandSet, 0 < C.q x ∧ ∀ s ∈ C.bandSet, C.after s w C.m = x

/-- All three assertions are constructed by the preceding lemmas. -/
def Ready (h : ℝ) (C : R.Control L) : Prop :=
  R.Prepared h C ∧ R.BandActions h C ∧ R.Reset C

/-- Lemma 4.3 for sufficiently small fixed δ and then h sufficiently near h_L.
This includes h_L itself. The parameters of the compact box stay fixed. -/
def resetGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → ∀ I, R.RateRange I → R.threshold L ∈ interior I →
    ∀ (g : ℝ → ℝ) (V : ℝ → R.State L → ℝ) pbar M S K R₀,
      R.Family I g V pbar M S K → R.LargeBox L pbar M R₀ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, R.Around L fun h =>
        h ∈ I ∧ ∃ C : R.Control L,
          C.c = g h ∧ C.V = V h ∧ C.pbar = pbar ∧ C.M = M ∧ C.S = S ∧ C.K = K ∧
          C.radius = R₀ ∧ C.δ = δ ∧ R.Ready h C

/-- An admissible neighborhood and a control package have to be produced from the retail
data. No prior family, compact set, optimal policy or value equation is supplied. -/
def readyGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → R.Around L fun h => ∃ C : R.Control L, R.Ready h C

/-- Coupling from all pairs of starting states using the same iid future. -/
def coalescenceGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∃ θ ∈ Ico (0 : ℝ) 1, ∀ s ∈ C.bandSet, ∀ t ∈ C.bandSet, ∀ n : ℕ,
      R.stream {D | ∃ j ≥ n*C.m, C.walk s D j ≠ C.walk t D j} ≤ ENNReal.ofReal (θ^n)

/-- The equation on the support uses precisely the constructed V and f. -/
def UniqueLaw (h : ℝ) (C : R.Control L) (μ : Measure (R.Pair L)) : Prop :=
  R.Minimizes h μ ∧ R.lawCost h μ = ENNReal.ofReal C.c ∧
  (∀ ν : Measure (R.Pair L), R.Minimizes h ν → ν = μ) ∧
  μ.fst.support ⊆ C.bandSet ∧ (∀ᵐ sa ∂μ, sa.2 = C.f sa.1) ∧
  ContinuousOn C.f μ.fst.support ∧
  ∀ s ∈ μ.fst.support, ∀ a, R.Optimal h C.c C.V s a ↔ a = C.f s

/-- Uniqueness of the minimizing joint law, independent of any density assumption. -/
def uniquenessGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∃ μ : Measure (R.Pair L), R.UniqueLaw h C μ ∧ R.SupportControl h C.c μ

end OWMR.Retail
