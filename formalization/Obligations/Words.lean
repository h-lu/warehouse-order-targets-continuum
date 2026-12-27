module

public import Obligations.Receipts

/-! Variation at positive orders, Lemma 6.1 and the optimized finite-list gap. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- A prefix that sends all band starts to one state. -/
def ResetState (C : R.Control L) (s : R.State L) : Prop :=
  s ∈ C.bandSet ∧ 0 < C.q s ∧ ∃ w : Fin C.m → R.Vec, (∀ j, w j ∈ C.U) ∧
    ∀ x ∈ C.bandSet, C.after x w C.m = s

/-- Hypothetical local constancy in §6, with the relative topology on demand words. -/
def LocalConstancy (C : R.Control L) (s : R.State L) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w ∈ R.wordBox k, 0 < C.q (C.after s w k) →
    ∀ᶠ w' in 𝓝[R.wordBox k] w, (C.f (C.after s w' k)).2 = (C.f (C.after s w k)).2

/-- Formula (6.1) and its implication for a minimizing occupancy from the common state. -/
def segmentGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∀ s, R.ResetState C s → R.LocalConstancy C s →
      let F := fun u => (C.f (C.update u R.A)).2
      (∀ k : ℕ, ∀ w ∈ R.wordBox k,
        let u := C.after s w k
        0 < C.q (C.update u R.A) ∧ (C.m ≤ k → F u = F s) ∧
        ∀ D ∈ R.box, (C.f (C.update u D)).2 = min (F u) ((C.f u).2 + ∑ i, D i)) ∧
      (∀ᵐ D ∂R.stream, ∀ᶠ t in atTop, (C.f (C.walk s D t)).2 = F s) ∧
      ∃ μ : Measure (R.Pair L), R.Minimizes h μ ∧ ∀ᵐ sa ∂μ, sa.2.2 = F s

/-- Data of a closed rectangle of words, a distinguished scalar coordinate, and an interval.
The first m vectors will be the common prefix. -/
structure WordData (C : R.Control L) where
  k : ℕ
  κ : ℝ
  left : Fin (C.m+k) → R.Vec
  right : Fin (C.m+k) → R.Vec
  date : Fin (C.m+k)
  store : Fin R.n
  a : ℝ
  b : ℝ
  P : (Fin (C.m+k) → R.Vec) → ℝ

namespace WordData
variable {R : Retail} {C : R.Control L} (W : R.WordData C)

/-- All words between the two corners, component by component. -/
def rect := Icc W.left W.right

/-- Common interval in order coordinates. -/
def interval := Icc W.a W.b

/-- Left endpoint of the distinguished scalar input. -/
def α := W.left W.date W.store

/-- Right endpoint of the distinguished scalar input. -/
def β := W.right W.date W.store

/-- Replace only x in the decomposition (x,y). -/
def replace (w : Fin (C.m+W.k) → R.Vec) (x : ℝ) : Fin (C.m+W.k) → R.Vec :=
  Function.update w W.date (Function.update (w W.date) W.store x)

/-- Demand block ending at t−1. All probability assertions use t ≥ m+k. -/
def event (t : ℕ) : Set (R.Process L) :=
  {u | R.window (C.m+W.k) (t-(C.m+W.k)) u ∈ W.rect}

end WordData

/-- All clauses of Lemma 6.1. The final coordinate is independent of the start on this
rectangle. The common state after m demands may depend on the prefix. -/
def Varying {C : R.Control L} (W : R.WordData C) : Prop :=
  1 ≤ W.k ∧ 0 < W.κ ∧ C.m ≤ W.date.val ∧ W.a < W.b ∧
  W.interval ⊆ Icc (-R.LA L) C.pbar ∧
  (∀ j i, 0 < W.left j i ∧ W.left j i < W.right j i ∧ W.right j i < R.A i) ∧
  (∀ j, j.val < C.m → ∀ i, C.lo i < W.left j i ∧ W.right j i < C.hi i) ∧
  ContinuousOn W.P W.rect ∧ 0 < R.words (C.m+W.k) W.rect ∧
  ∀ w ∈ W.rect,
    (∃ x ∈ C.bandSet, W.κ ≤ C.q x ∧ ∀ s ∈ C.bandSet, C.after s w C.m = x) ∧
    (∀ s ∈ C.bandSet, let y := C.after s w (C.m+W.k)
                      W.κ ≤ C.q y ∧ (C.f y).2 = W.P w) ∧
    min (W.P (W.replace w W.α)) (W.P (W.replace w W.β)) < W.a ∧
    W.b < max (W.P (W.replace w W.α)) (W.P (W.replace w W.β))

/-- Existence of a word witnessing genuine change in p at positive orders. -/
def wordGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C → R.NoConstant L h →
    ∃ W : R.WordData C, R.Varying W

/-- Unnormalized order-coordinate measure, the reflection of Λ at U. -/
def positiveP (μ : Measure (R.Pair L)) : Measure ℝ :=
  (μ.restrict {sa | 0 < R.order sa.1 sa.2}).map fun sa => sa.2.2

/-- Every interval point has positive-order mass in every neighborhood. -/
def intervalGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L) (μ : Measure (R.Pair L)),
    R.Ready h C → R.UniqueLaw h C μ → ∀ W : R.WordData C, R.Varying W →
      W.interval ⊆ (R.positiveP μ).support ∧
      Icc (R.U h - W.b) (R.U h - W.a) ⊆ (R.targets h μ).support ∧
      ∀ Q, R.Stationary μ Q → ∀ t ≥ C.m+W.k,
        0 < Q (W.event t) ∧ ∀ᵐ u ∂Q, u ∈ W.event t →
          W.κ ≤ R.order (u (t-W.k)).1.1 (u (t-W.k)).1.2 ∧
          W.κ ≤ R.order (u t).1.1 (u t).1.2 ∧
          (u t).1.2.2 = W.P (R.window (C.m+W.k) (t-(C.m+W.k)) u)

/-- A strict gap for the optimized physical infimum, after taking limits of varying lists. -/
def strictListGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L) (μ : Measure (R.Pair L)),
    R.Ready h C → R.UniqueLaw h C μ → ∀ W : R.WordData C, R.Varying W →
      ∀ J : ℕ, 1 ≤ J → ∀ ξ : R.Stock L, R.Valid ξ →
        ENNReal.ofReal C.c < R.gJ h J ξ ∧ R.gJ h J ξ < ⊤

/-- Collect the witnesses with a common right-hand neighborhood, before any density
hypothesis. Later estimates refer to this very control and law. -/
def transitionWitnessGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → R.RightOf L fun h =>
    ∃ (C : R.Control L) (μ : Measure (R.Pair L)) (W : R.WordData C),
      R.Ready h C ∧ R.UniqueLaw h C μ ∧ R.Varying W ∧ R.RightConclusions h C.c μ

end OWMR.Retail
