module

public import Obligations.Analysis
public import Obligations.Dynamics

/-! Receipt accounting and both sides of Proposition 3.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Unrestricted signed deficits, including the free-reallocation relaxation. -/
def FreeLaw (Q : Measure (R.Process L)) : Prop :=
  R.Fresh Q ∧ ∀ᵐ u ∂Q, ∀ t,
    let sa := (u t).1
    R.PhysicalState sa.1 ∧ R.Free sa.1 sa.2 ∧
    (u (t+1)).1.1 = R.nextState sa.1 sa.2 (u t).2

/-- The m consecutive demand vectors starting at date t. -/
def window {B : Type} (m t : ℕ) (u : R.Tape B) : Fin m → R.Vec :=
  fun j => (u (t+j.val)).2

/-- (3.4) at a receipt, using the earlier order coordinate p. -/
def regret (L : ℕ) (h a p b : ℝ) (v : R.Vec) : ℝ :=
  R.allocationCost h b v - R.m h b + (R.receipt L h p - R.receipt L h a)

/-- Pathwise iteration and conditional expectation at order time. -/
def receiptAccountingGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ a, R.BestReceipt L h a →
    (∀ (z : Seed) (s : R.State L) (π : R.Plan L z),
      R.Follows R.PhysicalState R.Free s π → R.FreeLaw (R.induced s π)) ∧
    ∀ Q : Measure (R.Process L), R.FreeLaw Q → ∀ t : ℕ,
      let k := t+(L : ℕ)
      let b := fun u : R.Process L => R.front (u k).1.1
      let p := fun u : R.Process L => (u t).1.2.2
      let r := fun u : R.Process L => R.regret L h a (p u) (b u) (u k).1.2.1
      (∀ᵐ u ∂Q, b u = p u + R.X L (R.window L t u) ∧ 0 ≤ r u) ∧
      (∀ B, MeasurableSet B →
        (∫⁻ u in R.seen t ⁻¹' B, ENNReal.ofReal (R.m h (b u)) ∂Q) =
          ∫⁻ u in R.seen t ⁻¹' B, ENNReal.ofReal (R.receipt L h (p u)) ∂Q) ∧
      R.lawCost h (R.marginal Q k) =
        ENNReal.ofReal (R.receipt L h a) + ∫⁻ u, ENNReal.ofReal (r u) ∂Q

/-- Liminf of expected charges, useful for lower estimates in either time convention. -/
def lowerAverage (N : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  liminf (fun t : ℕ => N t / (t : ℝ≥0∞)) atTop

/-- A lower bound on all histories and an attaining plan without individual shipment caps. -/
def freeValueGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ a, R.BestReceipt L h a →
    ∀ s : R.State L, R.PhysicalState s →
      (∀ (z : Seed) (π : R.Plan L z), R.Follows R.PhysicalState R.Free s π →
        ENNReal.ofReal (R.receipt L h a) ≤ lowerAverage (R.planTotal h s π)) ∧
      R.relaxed h s = ENNReal.ofReal (R.receipt L h a) ∧
      ∃ (z : Seed) (π : R.Plan L z), R.Follows R.PhysicalState R.Free s π ∧
        (∀ᵐ ω ∂R.experiment z, ∀ t,
          let sa := R.path s π ω t
          sa.2.2 = min (R.back sa.1) a ∧ R.Split h (R.front sa.1) sa.2.1) ∧
        upperAverage (R.planTotal h s π) = ENNReal.ofReal (R.receipt L h a)

/-- Geometric tail in disjoint blocks for a random date, allowing null exceptional inputs. -/
def BlockTail {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) (τ : Ω → ℕ) : Prop :=
  Measurable τ ∧ ∃ (k : ℕ) (θ : ℝ), 0 < k ∧ θ ∈ Ico 0 1 ∧
    ∀ n : ℕ, Q {ω | n*k < τ ω} ≤ ENNReal.ofReal (θ^n)

/-- An entry date, with arbitrary values on null histories where entry never occurs.
The event description uses the filtration completed up to null sets. -/
def EntryDate (z : Seed) (τ : z.Ω × (ℕ → R.Vec) → ℕ) : Prop :=
  BlockTail (R.experiment z) τ ∧ ∀ t : ℕ,
    ∃ A, MeasurableSet[R.info z t] A ∧ ∀ᵐ ω ∂R.experiment z, τ ω = t ↔ ω ∈ A

/-- The future is fresh even jointly with the entry time and an adapted observation.
The block estimate gives finite moments for all polynomial waiting costs. -/
def restartGoal : Prop :=
  ∀ (z : Seed) τ, R.EntryDate z τ →
    (∀ k : ℕ, Integrable (fun ω => (τ ω : ℝ)^k) (R.experiment z)) ∧
    ∀ (Y : Type) [MeasurableSpace Y] (x : ℕ → z.Ω × (ℕ → R.Vec) → Y),
      (∀ t, Measurable[R.info z t] (x t)) →
      let obs := fun ω => (τ ω, x (τ ω) ω)
      (R.experiment z).map (fun ω => (obs ω, R.future z (τ ω) ω)) =
        ((R.experiment z).map obs).prod R.stream

/-- Orders keep the base-stock form during the whole wait. The first L decisions after
readiness also withhold dispatches. Thereafter every minimizing nonnegative split fits. -/
def fitGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ a, a ≤ R.edge L →
    let S := R.U h - a
    ∃ (z : Seed) (π : R.Policy L z), R.Safe {S} π ∧
      (∀ t u H, R.Valid H.1 → (π.choose t (u,H)).1 = max (S - R.E H.1) 0) ∧
      ∀ ξ : R.Stock L, R.Valid ξ →
        upperAverage (R.N h ξ π) = ENNReal.ofReal (R.receipt L h a) ∧
        ∃ τ, R.EntryDate z τ ∧ ∀ᵐ ω ∂R.experiment z,
          let u := R.transformed h ξ π ω
          (∀ t, τ ω ≤ t ↔ 0 ≤ (u t).1.1 ∧ (u t).2.2 = a) ∧
          (∀ t < τ ω + (L : ℕ), (R.run ξ π ω t).2.2 = 0) ∧
          ∀ t ≥ τ ω + (L : ℕ),
            let b := R.front (u t).1
            (∀ i, b ≤ a + ((L : ℕ) : ℝ) * R.total - R.A i + ω.2 (t-1) i ∧
              b ≤ ω.2 (t-1) i ∧ ω.2 (t-1) i ≤ (u t).1.1 i) ∧
            (∀ v, R.Split h b v → v ≤ (u t).1.1) ∧ R.Split h b (u t).2.1

/-- The successive windows share L−1 vectors. The new demand at the first receipt
is exactly the last vector of the word. No constraint is imposed on the earlier p's. -/
def Obstructs (L : ℕ) (h a ε : ℝ) (w : Fin (L+1) → R.Vec) : Prop :=
  ∀ (p p' : ℝ) (v v' : R.Vec),
    let b := p + R.X L (fun j => w j.castSucc)
    let b' := p' + R.X L (fun j => w j.succ)
    0 ≤ v → 0 ≤ v' → b ≤ (∑ i, v i) → b' ≤ (∑ i, v' i) →
      v' ≤ v + w (Fin.last L) →
      ε ≤ R.regret L h a p b v + R.regret L h a p' b' v'

/-- A support point requiring an impossible increase and its positive-probability neighborhood. -/
def incompatibleGoal : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ h ∈ R.rates, ∀ a, R.BestReceipt L h a → R.edge L < a →
    ∃ (i : Fin R.n) (w : Fin (L+1) → R.Vec),
      R.A i = R.d ∧ w ∈ R.wordBox (L+1) ∧ w 0 = 0 ∧ w (Fin.last L) i = 0 ∧
      (let b := a + R.X L (fun j => w j.castSucc)
       let b' := a + R.X L (fun j => w j.succ)
       b < b' ∧ 0 < b' ∧ b' < R.turn h ∧
         ∀ v v', R.Split h b v → R.Split h b' v' → v i < v' i) ∧
      ∃ (ε : ℝ) (O : Set (Fin (L+1) → R.Vec)), 0 < ε ∧ IsOpen O ∧ w ∈ O ∧
        0 < R.words (L+1) O ∧ ∀ x ∈ O, R.Obstructs L h a ε x

/-- Uniform physical lower bounds, before taking any infimum over the policies. -/
def physicalBalanceGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ), h ∈ R.rates → ∀ a, R.BestReceipt L h a →
    ∃ δ : ℝ, 0 ≤ δ ∧ (R.edge L < a → 0 < δ) ∧
      ∀ (ξ : R.Stock L), R.Valid ξ → ∀ (z : Seed) (π : R.Policy L z), R.Admissible univ ξ π →
        ENNReal.ofReal (R.receipt L h a + δ) ≤ lowerAverage (R.M h ξ π) ∧
        ENNReal.ofReal (R.receipt L h a + δ) ≤ lowerAverage (R.N h ξ π)

end OWMR.Retail
