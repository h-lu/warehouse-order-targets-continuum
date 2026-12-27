module

public import Obligations.Grid
public import Obligations.Midpoint

/-! Reverse perturbations and the terminal comparison in §8.2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Linear cost of the grid discrepancy in (8.6). The reference path is u. -/
def linearTerm (h : ℝ) (u v : R.Process L) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N,
    let d := R.differences u v t
    (-h)*d 0 - ∑ i, deriv (R.Gi i) (R.u i h - (u t).1.2.1 i) * R.ships d i

/-- L¹ discrepancy remaining at N, with e = 0 before date 0. -/
def terminalError (u v : R.Process L) (N : ℕ) : ℝ :=
  (∑ i, |R.ships (R.differences u v ((N : ℤ)-1)) i|) +
    ∑ j : Fin (L : ℕ), |R.orderError u v ((N : ℤ) - ((L : ℕ) : ℤ) + (j.val : ℤ))|

/-- Postulated order and outflows, extrapolating through the reference in the reverse direction. -/
def proposed (lam : ℝ) (x y : R.Pair L) : ℝ × R.Out :=
  (R.quantity x - lam * (R.quantity y - R.quantity x),
    R.out x - lam • (R.out y - R.out x))

/-- Repair in the perturbed system's own stock, trimming positive parts in index order
or adding missing mass to the residual. -/
def repair (s : R.State L) (p : ℝ × R.Out) : R.Action :=
  let u := fun i => max (p.2 i) 0
  let diff := (∑ i, u i) - R.onHand s
  let flows := if 0 ≤ diff then u - R.fill u diff else Function.update u 0 (u 0 - diff)
  (s.1 - R.ships flows, R.back s - max p.1 0)

/-- Physical recursion for the repaired decisions. -/
def perturbedState (lam : ℝ) (u v : R.Process L) : ℕ → R.State L
  | 0 => (u 0).1.1
  | t+1 =>
      let s := perturbedState lam u v t
      R.nextState s (R.repair s (R.proposed lam (u t).1 (v t).1)) (u t).2

/-- The repaired plan can have signed retail deficits. -/
def perturbed (lam : ℝ) (u v : R.Process L) : R.Process L :=
  fun t =>
    let s := R.perturbedState lam u v t
    ((s, R.repair s (R.proposed lam (u t).1 (v t).1)), (u t).2)

/-- Comparison from the common reduced start, keeping the order and using v⁺. -/
def clippedState (w : R.Process L) : ℕ → R.State L
  | 0 => (w 0).1.1
  | t+1 => R.nextState (clippedState w t) (fun i => max ((w t).1.2.1 i) 0, (w t).1.2.2) (w t).2

/-- Clipped state and control trajectory for the Bellman comparison. -/
def positivePart (w : R.Process L) : R.Process L :=
  fun t => ((R.clippedState w t, (fun i => max ((w t).1.2.1 i) 0), (w t).1.2.2), (w t).2)

/-- Terminal bound on the distance in (8.8), using the repaired plan before clipping. -/
def terminalBound (u w : R.Process L) (N : ℕ) : ℝ :=
  (∑ i, |(w (N-1)).1.2.1 i - (u (N-1)).1.2.1 i|) +
    ∑ j, |(w N).1.1.2 j - (u N).1.1.2 j|

/-- Actual terminal distance to the reference after clipping, in the sum norm. -/
def terminalDistance (u w : R.Process L) (N : ℕ) : ℝ :=
  (∑ i, |(R.clippedState w N).1 i - (u N).1.1.1 i|) +
    ∑ j, |(R.clippedState w N).2 j - (u N).1.1.2 j|

/-- For each fixed history the repairs disappear for sufficiently small positive λ.
The threshold can depend on that history. -/
def ExactDirection (u v : R.Process L) (N : ℕ) (lam : ℝ) : Prop :=
  let w := R.perturbed lam u v
  (∀ t < N, (R.quantity (w t).1, R.out (w t).1) = R.proposed lam (u t).1 (v t).1 ∧
    R.out (w t).1 0 - R.out (u t).1 0 = lam * R.differences u v t 0 ∧
    (w t).1.2.1 - (u t).1.2.1 = (-lam) • R.ships (R.differences u v t)) ∧
  ∀ j : Fin (L : ℕ), (w N).1.1.2 j - (u N).1.1.2 j =
    -lam * R.orderError u v ((N : ℤ) - ((L : ℕ) : ℤ) + (j.val : ℤ))

/-- Pointwise differentiability of the repaired path cost at fixed N and a bound
allowing dominated convergence. The bound may depend on the finite horizon. -/
def perturbationGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∀ J : ℕ, 2 ≤ J → ∀ N : ℕ, 1 ≤ N →
      let F := fun lam s D => R.perturbed lam (C.trajectory s D) (C.rounded J s D)
      (∀ lam : ℝ, 0 < lam → R.AdaptedPath (F lam) ∧
        R.AdaptedPath (fun s D => R.positivePart (F lam s D))) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ s ∈ C.bandSet, ∀ D, R.InBox D →
        let u := C.trajectory s D
        let v := C.rounded J s D
        (∀ lam ∈ Ioc (0 : ℝ) 1,
          let w := F lam s D
          let x := R.positivePart w
          R.Possible s w ∧ R.Possible s x ∧
          (∀ t, R.Reduced (x t).1.1 ∧ R.Allowed (x t).1.1 (x t).1.2 ∧
            (x t).1.1.2 = (w t).1.1.2 ∧
            R.cost h (x t).1.1 (x t).1.2 ≤ R.cost h (w t).1.1 (w t).1.2) ∧
          (∀ t < N, ‖(w t).1 - (u t).1‖ ≤ B * lam) ∧
          R.terminalDistance u w N ≤ R.terminalBound u w N ∧
          R.terminalBound u w N + |R.pathSum h w N - R.pathSum h u N| ≤ B * lam) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), R.ExactDirection u v N lam) ∧
        Tendsto (fun lam => (R.pathSum h (F lam s D) N - R.pathSum h u N) / lam)
          (𝓝[>] 0) (𝓝 (-R.linearTerm h u v N)) ∧
        Tendsto (fun lam => R.terminalBound u (F lam s D) N / lam)
          (𝓝[>] 0) (𝓝 (R.terminalError u v N))

/-- Terminal value comparison (8.7) after clipping. The cost still uses the repaired
physical plan. Only the terminal state uses the clipped plan. -/
def reverseGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ, 2 ≤ J → ∀ N : ℕ, 1 ≤ N → ∀ s ∈ C.bandSet,
      ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        let u := C.trajectory s
        let w := fun D => R.perturbed lam (u D) (C.rounded J s D)
        let change := fun D => C.V (R.clippedState (w D) N) - C.V (C.walk s D N)
        let diff := fun D => R.pathSum h (w D) N - R.pathSum h (u D) N + change D
        Integrable diff R.stream ∧ 0 ≤ (∫ D, diff D ∂R.stream) ∧
        ∀ D, R.InBox D → |change D| ≤ K * R.terminalDistance (u D) (w D) N

/-- Lemma 8.1 for all grid sizes, regardless of the small-spacing condition. -/
def linearGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ J : ℕ, 2 ≤ J → ∀ s ∈ C.bandSet,
      let cost := fun D => R.linearTerm h (C.trajectory s D) (C.rounded J s D) N
      let err := fun D => R.terminalError (C.trajectory s D) (C.rounded J s D) N
      Integrable cost R.stream ∧ Integrable err R.stream ∧
      (∫ D, cost D ∂R.stream) ≤ K * (∫ D, err D ∂R.stream)

end OWMR.Retail
