module

public import Obligations.Information

/-! Physical timing, extended expected charges, and the one-sided comparison in §2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Maximum retail lead. -/
def longest : ℕ := Finset.univ.sup fun i => (R.lead i : ℕ)

/-- Initial post-demand position for t < ℓᵢ, before any new shipment can arrive. -/
def early (ξ : R.Stock L) (D : ℕ → R.Vec) (t : ℕ) (i : Fin R.n) : ℝ :=
  ξ.2.1 i + (∑ j : Fin ((R.lead i : ℕ) - 1),
    if j.val < t then ξ.2.2.2 i j else 0) - ∑ k ∈ Finset.range (t+1), D k i

/-- Charges due to the initial retail pipelines. -/
def initialCharge (ξ : R.Stock L) : ℝ≥0∞ :=
  ∫⁻ D, ∑ i, ∑ t ∈ Finset.range (R.lead i : ℕ),
    ENNReal.ofReal (R.loss i (R.early ξ D t i)) ∂R.stream

/-- M_T, before or after clipping. -/
def M (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) (T : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ t ∈ Finset.range T,
    ENNReal.ofReal (R.shifted h (R.run ξ π ω t).1 (R.run ξ π ω t).2) ∂R.experiment z

/-- Conservation, the pipeline lag, and the post-demand accounting identity. -/
def timingGoal : Prop :=
  ∀ (L : ℕ+) (ξ : R.Stock L),
    (∀ (a : R.Flow) (D : R.Vec),
      R.x (R.step ξ a D) = R.y ξ a - D ∧
      R.E (R.step ξ a D) = R.E ξ + a.1 - ∑ i, D i) ∧
    ∀ (z : Seed) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ),
      let u := R.run ξ π ω
      (u (t+1)).1 = R.step (u t).1 (u t).2 (ω.2 t) ∧
      (u (t+(L : ℕ))).1.1 =
        R.W (u (t+((L : ℕ)-1))).1 (u (t+((L : ℕ)-1))).2 + (u t).2.1 ∧
      ∀ i, (t < (R.lead i : ℕ) → (u t).1.2.1 i - ω.2 t i = R.early ξ ω.2 t i) ∧
        (u (t+(R.lead i : ℕ))).1.2.1 i - ω.2 (t+(R.lead i : ℕ)) i =
          R.y (u t).1 (u t).2 i - ∑ j ∈ Finset.range ((R.lead i : ℕ)+1), ω.2 (t+j) i

/-- Conditional expected loss tested against all events known at the decision.
The nonnegative integral permits competitors with infinite expectations. -/
def conditionalShiftGoal : Prop :=
  ∀ (L : ℕ+) (ξ : R.Stock L) (z : Seed) (π : R.Policy L z) (t : ℕ) (i : Fin R.n)
    (B : Set (z.Ω × (ℕ → R.Vec))), MeasurableSet[R.info z t] B →
      let k := t + (R.lead i : ℕ)
      (∫⁻ ω in B, ENNReal.ofReal
        (R.loss i ((R.run ξ π ω k).1.2.1 i - ω.2 k i)) ∂R.experiment z) =
      ∫⁻ ω in B, ENNReal.ofReal
        (R.Gi i (R.y (R.run ξ π ω t).1 (R.run ξ π ω t).2 i)) ∂R.experiment z

/-- Equation (2.4) and its implication on the physical criterion. -/
def sandwichGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ ξ : R.Stock L, R.Valid ξ →
    R.initialCharge ξ < ⊤ ∧ ∀ (z : Seed) (π : R.Policy L z), R.Admissible univ ξ π →
      (∀ᵐ ω ∂R.experiment z, ∀ t,
        let sa := R.run ξ π ω t
        R.Valid sa.1 ∧ 0 ≤ R.charge h sa.1 sa.2 (ω.2 t) ∧ 0 ≤ R.shifted h sa.1 sa.2) ∧
      (∀ T ≥ R.longest, R.M h ξ π (T - R.longest) ≤ R.N h ξ π T ∧
          R.N h ξ π T ≤ R.M h ξ π T + R.initialCharge ξ) ∧
      upperAverage (R.M h ξ π) = upperAverage (R.N h ξ π)

/-- A witness for surjectivity. The actual controlled system keeps all its own pipelines. -/
def liftState (h : ℝ) (s : R.State L) : R.Stock L :=
  ((∑ i, s.1 i) - R.front s, fun i => R.u i h - s.1 i,
   fun j => s.2 (Fin.cast (Nat.sub_add_cancel L.pos) j.castSucc) -
            s.2 (Fin.cast (Nat.sub_add_cancel L.pos) j.succ), 0)

/-- Both directions of (2.6)–(2.9), before taking any averages. -/
def coordinatesGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates →
    Measurable (R.project (L := L) h) ∧ Measurable (R.liftState (L := L) h) ∧
    Measurable (fun sa : R.Pair L => R.decode sa.1 sa.2) ∧
    (∀ s : R.State L, R.PhysicalState s →
      R.Valid (R.liftState h s) ∧ R.project h (R.liftState h s) = s ∧
      ∀ a, R.Free s a → 0 ≤ R.cost h s a ∧ ∀ D, R.PhysicalState (R.nextState s a D)) ∧
    (∀ ξ : R.Stock L, R.Valid ξ →
      let s := R.project h ξ
      R.PhysicalState s ∧ R.back s = R.U h - R.E ξ ∧
      (∀ a, R.Feasible ξ (R.decode s a) ↔ R.Capped s a) ∧
      (∀ a, R.encode h ξ (R.decode s a) = a) ∧
      ∀ q, R.Feasible ξ q →
        let a := R.encode h ξ q
        R.decode s a = q ∧ R.Capped s a ∧ a.2 = R.U h - (R.E ξ + q.1) ∧
        R.W ξ q = (∑ i, a.1 i) - R.front s ∧ R.shifted h ξ q = R.cost h s a ∧
        ∀ D, R.Valid (R.step ξ q D) ∧ R.project h (R.step ξ q D) = R.nextState s a D) ∧
    ∀ s : R.State L, R.Reduced s → ∀ a, R.Allowed s a → ∀ D ∈ R.box,
       R.Reduced (R.nextState s a D)

/-- Physical decisions in transformed coordinates, including the signed initial segment. -/
def transformed (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z)
    (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) : R.Pair L :=
  let sa := R.run ξ π ω t
  (R.project h sa.1, R.encode h sa.1 sa.2)

/-- Law of transformed and possibly signed trajectories. -/
def transformedLaw (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) : Measure (R.Process L) :=
  (R.experiment z).map fun ω t => (R.transformed h ξ π ω t, ω.2 t)

/-- Direct simulation by a plan retaining the original history, and lifting plans without
replacing the initial physical pipelines by the surjectivity witness. -/
def simulationGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ (ξ : R.Stock L), R.Valid ξ →
    ∀ (z : Seed) (targets : Set ℝ),
      (∀ π : R.Policy L z, R.Admissible targets ξ π →
        R.Fresh (R.transformedLaw h ξ π) ∧
        ∃ ρ : R.Plan L z, R.Follows R.PhysicalState R.Capped (R.project h ξ) ρ ∧
          (∀ ω, R.path (R.project h ξ) ρ ω = R.transformed h ξ π ω) ∧
          R.planTotal h (R.project h ξ) ρ = R.M h ξ π) ∧
      (∀ ρ : R.Plan L z, R.Follows R.PhysicalState R.Capped (R.project h ξ) ρ →
        (∀ᵐ ω ∂R.experiment z, ∀ t,
          let sa := R.path (R.project h ξ) ρ ω t
          0 < R.order sa.1 sa.2 → R.U h - sa.2.2 ∈ targets) →
        ∃ π : R.Policy L z, R.Admissible targets ξ π ∧
          (∀ ω, R.transformed h ξ π ω = R.path (R.project h ξ) ρ ω) ∧
          R.M h ξ π = R.planTotal h (R.project h ξ) ρ)

/-- The entire clipping comparison at a given start, on identical random inputs. -/
def Clipped (h : ℝ) (ξ : R.Stock L) (π π' : R.Policy L z) : Prop :=
  R.Admissible univ ξ π' ∧
  (∀ᵐ ω ∂R.experiment z, ∀ t,
    let sa := R.transformed h ξ π ω t
    let sb := R.transformed h ξ π' ω t
    let x := R.run ξ π ω t
    let y := R.run ξ π' ω t
    y.2.1 = x.2.1 ∧ sb.1.2 = sa.1.2 ∧ sb.2.2 = sa.2.2 ∧
    sa.1.1 ≤ sb.1.1 ∧ sa.2.1 ≤ sb.2.1 ∧ sb.2.1 ≤ sb.1.1 ∧ R.Capped sb.1 sb.2 ∧
    (∀ i, sb.2.1 i = max (sa.2.1 i) (min (sb.1.1 i) 0) ∧
      (sb.1.1 i < 0 → (R.transformed h ξ π' ω (t+1)).1.1 i = sb.1.1 i + ω.2 t i) ∧
      (0 ≤ sb.1.1 i → 0 ≤ sb.2.1 i ∧ 0 ≤ (R.transformed h ξ π' ω (t+1)).1.1 i)) ∧
    (R.run ξ π' ω (t+1)).1.1 - (R.run ξ π ω (t+1)).1.1 =
      R.W y.1 y.2 - R.W x.1 x.2 ∧
    R.W y.1 y.2 - R.W x.1 x.2 = ∑ i, (sb.2.1 i - sa.2.1 i) ∧
    R.shifted h y.1 y.2 - R.shifted h x.1 x.2 =
      ∑ i, (R.phi h i (sb.2.1 i) - R.phi h i (sa.2.1 i)) ∧
    R.shifted h y.1 y.2 ≤ R.shifted h x.1 x.2) ∧
  ∀ T, R.M h ξ π' T ≤ R.M h ξ π T

/-- Never outside the reduced constraints again from date t onward. -/
def Inside (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z)
    (t : ℕ) (ω : z.Ω × (ℕ → R.Vec)) : Prop :=
  ∀ j ≥ t, let sa := R.transformed h ξ π ω j
           R.Reduced sa.1 ∧ R.Allowed sa.1 sa.2

/-- Uniformity in all policies and lists for fixed ξ. -/
def clippingGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ ξ : R.Stock L, R.Valid ξ →
    ∃ (block : ℕ) (θ : ℝ), 0 < block ∧ θ ∈ Ico 0 1 ∧
      ∀ (targets : Set ℝ) (z : Seed) (π : R.Policy L z), R.Admissible targets ξ π →
        ∃ π' : R.Policy L z, R.Clipped h ξ π π' ∧ R.Admissible targets ξ π' ∧
          ∀ n : ℕ, R.experiment z {ω | ¬ R.Inside h ξ π' (n*block) ω} ≤
            ENNReal.ofReal (θ ^ n)

end OWMR.Retail
