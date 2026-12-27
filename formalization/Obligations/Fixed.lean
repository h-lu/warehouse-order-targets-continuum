module

public import Obligations.Feedback

/-! Fixed-coordinate controls and perturbation of a positive order in §5.1 and Appendix A.4. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Invariant domain X_a. -/
def fixedSet (L : ℕ+) (a : ℝ) : Set (R.State L) :=
  {s | R.Reduced s ∧ a ≤ R.back s ∧
    ∀ j, s.2 j ≤ (((L : ℕ) : ℝ) - (j.val : ℝ)) * R.total}

/-- Fix p on all dates, including skips. -/
def FixedChoice (a : ℝ) (s : R.State L) (b : R.Action) : Prop :=
  R.Allowed s b ∧ b.2 = a

/-- Infinite discounted value with p fixed. -/
def fixedDiscount (h a β : ℝ) (s : R.State L) : ℝ≥0∞ :=
  sInf {x | ∃ (z : Seed) (π : R.Plan L z),
    R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π ∧ R.discounted h β s π = x}

/-- The normalization in Appendix A.4. This identifies the value used in Lemma 5.3. -/
def FixedLimit (h a c : ℝ) (V : R.State L → ℝ) : Prop :=
  ∃ (β m : ℕ → ℝ) (v : ℕ → R.State L → ℝ),
    StrictMono β ∧ (∀ j, β j ∈ Ico (1/2) 1) ∧ Tendsto β atTop (𝓝 1) ∧
    (∀ j s, s ∈ R.fixedSet L a → 0 ≤ v j s ∧
      R.fixedDiscount h a (β j) s = ENNReal.ofReal (v j s)) ∧
    (∀ j, IsGLB (v j '' R.fixedSet L a) (m j)) ∧
    Tendsto (fun j => (1 - β j) * m j) atTop (𝓝 c) ∧
    ∀ B ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ s ∈ R.fixedSet L a, ‖s‖ ≤ B →
      |v j s - m j - V s| < ε

/-- Split attaining (5.2). -/
def FixedMin (h a c : ℝ) (V : R.State L → ℝ) (s : R.State L) (v : R.Vec) : Prop :=
  R.Allowed s (v,a) ∧ c + V s = R.objective h V s (v,a)

/-- Selector for the equation on X_a. -/
def FixedSelector (h a c : ℝ) (V : R.State L → ℝ) (f : R.State L → R.Vec) : Prop :=
  Measurable f ∧ ∀ s ∈ R.fixedSet L a, R.FixedMin h a c V s (f s)

/-- Restricted equation with the boundedness and clipping properties in Appendix A.4. -/
def FixedValue (h a c : ℝ) (V : R.State L → ℝ) : Prop :=
  R.FixedLimit h a c V ∧ 0 ≤ c ∧ ConvexOn ℝ (R.fixedSet L a) V ∧
  (∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ R.fixedSet L a, V s ∈ Icc 0 K ∧
    ∀ t ∈ R.fixedSet L a, |V s - V t| ≤ K * ‖s-t‖) ∧
  (∃ f, R.FixedSelector h a c V f) ∧
  ∀ s ∈ R.fixedSet L a, V (fun i => min (s.1 i) (R.LA L), s.2) = V s ∧
    ∀ v, R.Allowed s (v,a) →
      Integrable (fun D => V (R.nextState s (v,a) D)) R.day ∧
      c + V s ≤ R.objective h V s (v,a) ∧
      (R.FixedMin h a c V s v → ∀ i, v i ≤ R.LA L)

/-- Lemma 5.1 includes attainment from each state and a bound against any policy with
p fixed, in particular an invariant law without a first moment restriction. -/
def fixedValueGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ a ∈ Ioo (-R.LA L) 0,
    (∀ s ∈ R.fixedSet L a, ∀ v, R.Allowed s (v,a) → ∀ D ∈ R.box,
       R.nextState s (v,a) D ∈ R.fixedSet L a) ∧
    (∃ (c : ℝ) (V : R.State L → ℝ), R.FixedValue h a c V) ∧
    ∀ (c : ℝ) (V : R.State L → ℝ), R.FixedValue h a c V →
      (∀ g, R.Gain L h g → g ≤ c) ∧
      (∀ s ∈ R.fixedSet L a,
        (∀ f, R.FixedSelector h a c V f →
          ∃ (z : Seed) (π : R.Plan L z), R.Uses s π (fun x => (f x,a)) ∧
            R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π ∧
            Tendsto (fun T : ℕ => R.planTotal h s π T / (T : ℝ≥0∞)) atTop
              (𝓝 (ENNReal.ofReal c))) ∧
        ∀ (z : Seed) (π : R.Plan L z), R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π →
          ENNReal.ofReal c ≤ lowerAverage (R.planTotal h s π)) ∧
      ∀ μ : Measure (R.Pair L), R.Invariant μ → (∀ᵐ sa ∂μ, sa.2.2 = a) →
        μ.fst.support ⊆ R.fixedSet L a ∧ ENNReal.ofReal c ≤ R.lawCost h μ

/-- Warehouse coordinates other than the first. The empty tail for L = 1 has one value. -/
abbrev Tail (L : ℕ+) := Fin ((L : ℕ)-1) → ℝ

/-- Tail z = (b₁,...,b_{L−1}) of a state. -/
def tail (s : R.State L) : Tail L :=
  fun j => s.2 (Fin.cast (Nat.sub_add_cancel L.pos) j.succ)

/-- Reassemble warehouse coordinates for fixed retail caps r and a varying front b. -/
def assemble (r : R.Vec) (b : ℝ) (ζ : Tail L) : R.State L :=
  (r, fun j => Fin.cons (α := fun _ => ℝ) b ζ (Fin.cast (Nat.sub_add_cancel L.pos).symm j))

/-- Only the tail, p and the current split affect the successor. -/
def fixedNext (a : ℝ) (ζ : Tail L) (v D : R.Vec) : R.State L :=
  R.nextState (R.assemble 0 0 ζ) (v,a) D

/-- Continuation expectation, without immediate costs. -/
def continuation (a : ℝ) (V : R.State L → ℝ) (ζ : Tail L) (v : R.Vec) : ℝ :=
  ∫ D, V (R.fixedNext a ζ v D) ∂R.day

/-- Objective J_z from (5.3). -/
def fixedJ (h a : ℝ) (V : R.State L → ℝ) (ζ : Tail L) (v : R.Vec) : ℝ :=
  (∑ i, R.phi h i (v i)) + R.continuation a V ζ v

/-- Value W_z with the actual individual caps, distinct from the residual at the warehouse. -/
def fixedW (h a : ℝ) (V : R.State L → ℝ) (ζ : Tail L) (r : R.Vec) (b : ℝ) : ℝ :=
  sInf {x | ∃ v : R.Vec, 0 ≤ v ∧ v ≤ r ∧ b ≤ (∑ i, v i) ∧ R.fixedJ h a V ζ v = x}

/-- Uncapped value M_z, used on generated tails. -/
def fixedM (h a : ℝ) (V : R.State L → ℝ) (ζ : Tail L) (b : ℝ) : ℝ :=
  sInf {x | ∃ v : R.Vec, 0 ≤ v ∧ b ≤ (∑ i, v i) ∧ R.fixedJ h a V ζ v = x}

/-- Receipt slopes with the caps and the tail held fixed. -/
def leftW (h a : ℝ) (V : R.State L → ℝ) (s : R.State L) : ℝ :=
  derivWithin (R.fixedW h a V (R.tail s) s.1) (Iio (R.front s)) (R.front s)

/-- Right derivative of the same constrained value. -/
def rightW (h a : ℝ) (V : R.State L → ℝ) (s : R.State L) : ℝ :=
  derivWithin (R.fixedW h a V (R.tail s) s.1) (Ioi (R.front s)) (R.front s)

/-- Use fixed-coordinate minimizing splits along any nonanticipating trajectory. -/
def FixedProcess (h a c : ℝ) (V : R.State L → ℝ) (s : R.State L)
    (Q : Measure (R.Process L)) : Prop :=
  R.Lawful Q ∧ ∀ᵐ u ∂Q, (u 0).1.1 = s ∧ ∀ t,
    (u t).1.1 ∈ R.fixedSet L a ∧ (u t).1.2.2 = a ∧
    R.FixedMin h a c V (u t).1.1 (u t).1.2.1

/-- Directional sandwich tested on the state distribution at the first order's receipt. -/
def Neutral (h a : ℝ) (V : R.State L → ℝ) (ν : Measure (R.State L)) : Prop :=
  Integrable (R.leftW h a V) ν ∧ Integrable (R.rightW h a V) ν ∧
  (∀ᵐ s ∂ν, let W := R.fixedW h a V (R.tail s) s.1
            let b := R.front s
            DifferentiableWithinAt ℝ W (Iio b) b ∧ DifferentiableWithinAt ℝ W (Ioi b) b) ∧
  (∫ s, R.leftW h a V s ∂ν) ≤ h ∧ h ≤ (∫ s, R.rightW h a V s ∂ν)

/-- The constrained minimum in (5.4) is attained and agrees with the value equation. -/
def fixedIdentityGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ a ∈ Ioo (-R.LA L) 0,
    ∀ (c : ℝ) (V : R.State L → ℝ), R.FixedValue h a c V →
      ∀ s ∈ R.fixedSet L a,
        let W := R.fixedW h a V (R.tail s) s.1 (R.front s)
        V s = R.refCost h - c - h * R.front s + W ∧
        (∀ v, R.Allowed s (v,a) → W ≤ R.fixedJ h a V (R.tail s) v ∧
          (R.FixedMin h a c V s v ↔ R.fixedJ h a V (R.tail s) v = W)) ∧
        ∃ Q, R.FixedProcess h a c V s Q

/-- Lemma 5.2. The value difference has a nonempty closed maximum set.
The derivative claim only starts where the order quantity is positive. -/
def neutralGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ a ∈ Ioo (-R.LA L) 0,
    ∀ (c : ℝ) (V Vₐ : R.State L → ℝ), R.Constructed h c V → R.Gain L h c →
      R.FixedValue h a c Vₐ →
      let Z := {s ∈ R.fixedSet L a | ∀ t ∈ R.fixedSet L a, V t - Vₐ t ≤ V s - Vₐ s}
      Z.Nonempty ∧ IsClosed Z ∧ ∀ s ∈ Z,
        (∀ v, R.FixedMin h a c Vₐ s v → R.Optimal h c V s (v,a) ∧
          ∀ D ∈ R.box, R.nextState s (v,a) D ∈ Z) ∧
        (a < R.back s → ∀ Q, R.FixedProcess h a c Vₐ s Q →
          R.Neutral h a Vₐ (R.marginal Q L).fst)

end OWMR.Retail
