module

public import Obligations.Feedback

/-! Explicit physical grid recursion, sign preservation and the drift bound in §8.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Warehouse stock available at a decision, before dispatch. -/
def onHand (s : R.State L) : ℝ := (∑ i, s.1 i) - R.front s

/-- Residual first, then the n irreversible dispatches. -/
abbrev Out := Fin (R.n+1) → ℝ

/-- Pack the non-order flows. -/
def out (x : R.Pair L) : R.Out :=
  Fin.cons (α := fun _ => ℝ) ((∑ i, x.2.1 i) - R.front x.1) (x.1.1 - x.2.1)

/-- Return the dispatch components of a vector of outflows. -/
def ships (u : R.Out) : R.Vec := Fin.tail (α := fun _ => ℝ) u

/-- Allocate a nonnegative amount in index order, up to the given nonnegative capacities. -/
def fill (u : R.Out) (x : ℝ) : R.Out :=
  fun j => min (u j) (max (x - ∑ i ∈ Finset.Iio j, u i) 0)

/-- Cut the shortage or add the surplus to the first positive reference outflow. -/
def smallFlows (u : R.Out) (x : ℝ) : R.Out :=
  if 0 ≤ x then u - R.fill u x
  else fun j => u j - (if 0 < u j ∧ ∀ i < j, u i = 0 then x else 0)

/-- Allocate the signed differences in the large-shipment case.
Meet every negative bound first, then fill the required remainder. -/
def largeFlows (bounds : R.Out) (e : ℝ) : R.Out :=
  let neg := fun i => min (bounds i) 0
  let pos := fun i => max (bounds i) 0
  bounds - (neg + R.fill pos (e - ∑ i, neg i))

namespace Control
variable {R : Retail} (C : R.Control L)

/-- Grid spacing. Only J ≥ 2 is used. -/
def spacing (J : ℕ) : ℝ := (C.pbar + R.LA L) / ((J : ℝ)-1)

/-- Uniform grid of J postorder coordinates. -/
def grid (J : ℕ) : Finset ℝ :=
  (Finset.range J).image fun i : ℕ => -R.LA L + (i : ℝ) * C.spacing J

/-- Actual physical targets corresponding to the grid. -/
def levels (h : ℝ) (J : ℕ) : Finset ℝ := (C.grid J).image (fun p => R.U h - p)

/-- Round a positive reference order up in p, capped at the actual order bound.
A zero reference order forces a skip. -/
def roundP (J : ℕ) (s t : R.State L) : ℝ :=
  if 0 < C.q s then
    min (R.back t) (sInf {x ∈ (C.grid J : Set ℝ) | (C.f s).2 ≤ x})
  else R.back t

/-- Grid dispatch as a function of the simulated reference state s and actual state t.
The previous retail differences are t.r − s.r, the incoming order error is t.b₀ − s.b₀. -/
def gridAction (J : ℕ) (s t : R.State L) : R.Action :=
  let u := R.out (s,C.f s)
  let B := u + Fin.cons (α := fun _ => ℝ) 0 (t.1 - s.1)
  let flows :=
    if ∃ i, (R.ships u) i < C.ρ then R.smallFlows u (R.onHand s - R.onHand t)
    else R.largeFlows B (R.front t - R.front s)
  (t.1 - R.ships flows, C.roundP J s t)

/-- Simulation from a common start. Signed retail deficits are allowed in the grid plan. -/
def gridState (J : ℕ) (s : R.State L) (D : ℕ → R.Vec) : ℕ → R.State L
  | 0 => s
  | k+1 =>
      let t := gridState J s D k
      R.nextState t (C.gridAction J (C.walk s D k) t) (D k)

/-- Actual grid plan in deficit coordinates. -/
def rounded (J : ℕ) (s : R.State L) (D : ℕ → R.Vec) : R.Process L :=
  fun k =>
    let t := C.gridState J s D k
    ((t, C.gridAction J (C.walk s D k) t), D k)

end Control

/-- The trajectory rule is Borel in the initial state and the observed demand prefix only. -/
def AdaptedPath (F : R.State L → (ℕ → R.Vec) → R.Process L) : Prop :=
  (∀ s D t, (F s D t).2 = D t) ∧
  ∀ t, ∃ f : R.State L × (Fin t → R.Vec) → R.Pair L, Measurable f ∧
    ∀ s D, (F s D t).1 = f (s, fun j => D j.val)

/-- All support paths, without a null exceptional set. -/
def InBox (D : ℕ → R.Vec) : Prop := ∀ t, D t ∈ R.box

/-- Physical dynamics in the signed coordinates. -/
def Possible (s : R.State L) (u : R.Process L) : Prop :=
  (u 0).1.1 = s ∧ ∀ t, R.PhysicalState (u t).1.1 ∧ R.Capped (u t).1.1 (u t).1.2 ∧
    (u (t+1)).1.1 = R.nextState (u t).1.1 (u t).1.2 (u t).2

/-- Postorder error e, extended by zero at negative times. -/
def orderError (u v : R.Process L) (k : ℤ) : ℝ :=
  if 0 ≤ k then (v k.toNat).1.2.2 - (u k.toNat).1.2.2 else 0

/-- Signed d vector. Residual and retail positions use reference minus grid.
For retail deficits the sign is therefore reversed. -/
def differences (u v : R.Process L) (k : ℤ) : R.Out :=
  if 0 ≤ k then
    let x := (u k.toNat).1
    let y := (v k.toNat).1
    Fin.cons (α := fun _ => ℝ) (R.out x 0 - R.out y 0) (y.2.1 - x.2.1)
  else 0

/-- Total negative error ν. -/
def negError (u v : R.Process L) (k : ℤ) : ℝ :=
  ∑ j, max (-R.differences u v k j) 0

/-- The flow identities (8.1)–(8.4) and the bound in the small-shipment case. -/
def GridIdentities (C : R.Control L) (J : ℕ) (u v : R.Process L) : Prop :=
  let e := R.orderError u v
  let d := R.differences u v
  let ν := R.negError u v
  ∀ t : ℕ,
    let k := (t : ℤ)
    let j := k - ((L : ℕ) : ℤ)
    let x := (u t).1
    let y := (v t).1
    let q := R.order x.1 x.2
    let q' := R.order y.1 y.2
    let σ := R.ships (R.out x)
    e k ∈ Icc 0 (C.spacing J) ∧ R.back y.1 = x.2.2 + q + e (k-1) ∧
    q' = q + e (k-1) - e k ∧ (0 < q' → y.2.2 ∈ C.grid J) ∧
    (q = 0 → q' = 0) ∧ (∀ i, R.out x i = 0 → R.out y i = 0) ∧
    (R.onHand x.1 = 0 → R.onHand y.1 = 0) ∧
    (∑ i, d k i) = e j ∧ R.ships (R.out y) = σ + R.ships (d (k-1)) - R.ships (d k) ∧
    R.onHand x.1 - R.onHand y.1 = d (k-1) 0 + e j - e (j-1) ∧
    (∑ i, |d k i|) = 2*ν k + e j ∧
    ((∃ i, σ i < C.ρ) → ν k ≤ ν (k-1) + C.spacing J) ∧
    ((∀ i, C.ρ ≤ σ i) →
      ν k = (∑ i, max (-(σ i + R.ships (d (k-1)) i)) 0) ∧
      ν k ≤ max (ν (k-1) - C.ρ) 0)

/-- The grid is fixed before demands and the signed trajectory is feasible on every word. -/
def gridGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C → ∀ J : ℕ, 2 ≤ J →
    (C.grid J).card = J ∧ (C.levels h J).card = J ∧ -R.LA L ∈ C.grid J ∧
    C.pbar ∈ C.grid J ∧ 0 < C.spacing J ∧ C.spacing J ≤ 2*(C.pbar + R.LA L)/(J : ℝ) ∧
    R.AdaptedPath C.trajectory ∧ R.AdaptedPath (C.rounded J) ∧
    ∀ s ∈ C.bandSet, ∀ D, R.InBox D →
      R.Possible s (C.rounded J s D) ∧ R.GridIdentities C J (C.trajectory s D) (C.rounded J s D)

open scoped Classical

/-- Reflected walk dominating the negative error in units of grid spacing. -/
def drift (C : R.Control L) (m : ℕ) (D : ℕ → R.Vec) : ℕ → ℝ
  | 0 => 1
  | t+1 => max (drift C m D t + if D t ∈ C.U then -(m : ℝ) else 1) 0

/-- Negative mean increment for the reflected walk. -/
def NegativeDrift (C : R.Control L) (m : ℕ) : Prop :=
  0 < m ∧ 1 - R.day.real C.U < R.day.real C.U * (m : ℝ)

/-- The exponential estimate and (8.5). Bounds are uniform in the common start and time. -/
def secondMomentGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    (∃ m, R.NegativeDrift C m) ∧ ∀ m, R.NegativeDrift C m →
      ∃ lam a B K : ℝ, 0 < lam ∧ a ∈ Ioo 0 1 ∧ 0 < B ∧ 0 < K ∧
        a = (∫ D, Real.exp (lam * (if D ∈ C.U then -(m : ℝ) else 1)) ∂R.day) ∧
        (∀ t : ℕ,
          let exp := fun t D => Real.exp (lam * R.drift C m D t)
          Integrable (exp t) R.stream ∧
          (∫ D, exp (t+1) D ∂R.stream) ≤ 1 + a * (∫ D, exp t D ∂R.stream) ∧
          (∫ D, R.drift C m D t ^ 2 ∂R.stream) ≤ B) ∧
        ∀ J : ℕ, 2 ≤ J → C.spacing J ≤ C.ρ / (m : ℝ) →
          ∀ s ∈ C.bandSet, ∀ t : ℕ,
            (∀ D, R.InBox D →
              R.negError (C.trajectory s D) (C.rounded J s D) t ≤ C.spacing J * R.drift C m D t) ∧
            let sq := fun D =>
              (∑ i, |R.differences (C.trajectory s D) (C.rounded J s D) t i|)^2
            Integrable sq R.stream ∧ (∫ D, sq D ∂R.stream) ≤ K * C.spacing J ^ 2

end OWMR.Retail
