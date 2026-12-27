module

public import Obligations.Perturbation
public import Obligations.Lower

/-! Finite entry, quantitative grid performance, and the physical upper bound in §8. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Entry at the low endpoint of the coordinate grid. Law factorization keeps the whole
future independent of the entry state and time. The same policy runs from all starts. -/
def gridEntryGoal : Prop :=
  ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C → ∀ J : ℕ, 2 ≤ J →
    ∃ (z : Seed) (π : R.Policy L z), R.Safe (C.levels h J) π ∧
      ∀ ξ : R.Stock L, R.Valid ξ → ∃ τ,
        R.EntryDate z τ ∧
        (∫⁻ ω, ∑ t ∈ Finset.range (τ ω), ENNReal.ofReal
          (R.shifted h (R.run ξ π ω t).1 (R.run ξ π ω t).2) ∂R.experiment z) < ⊤ ∧
        (let x := fun ω => (τ ω, (R.transformed h ξ π ω (τ ω)).1)
         (R.experiment z).map (fun ω => (x ω, R.future z (τ ω) ω)) =
           ((R.experiment z).map x).prod R.stream) ∧
        ∀ᵐ ω ∂R.experiment z,
          let u := R.transformed h ξ π ω
          let t := τ ω - ((L : ℕ)+1)
          let s := (u (τ ω)).1
          t + (L : ℕ) + 1 = τ ω ∧ (∀ j < t, (R.run ξ π ω j).2 = 0) ∧
          R.Reduced (u t).1 ∧ -R.LA L ≤ R.back (u t).1 ∧
          (R.run ξ π ω t).1.2.2.1 = 0 ∧ (R.run ξ π ω t).1.2.2.2 = 0 ∧
          (∀ j ∈ Finset.Ico t (τ ω), (u j).2.2 = -R.LA L ∧ 0 ≤ (u j).2.1 ∧
            (∑ i, (u j).2.1 i) = max (R.front (u j).1) 0) ∧
          s ∈ C.bandSet ∧ s.1 = ω.2 (τ ω-1) ∧
          ∀ k, u (τ ω+k) = (C.rounded J s (R.future z (τ ω) ω) k).1

/-- The O(Δ) term does not scale with N. The second-order remainder does. -/
def finiteGridGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∀ m, R.NegativeDrift C m → ∃ B K K' : ℝ, 0 < B ∧ 0 < K ∧ 0 < K' ∧
      ∀ J : ℕ, 2 ≤ J → C.spacing J ≤ C.ρ/(m : ℝ) → ∀ s ∈ C.bandSet, ∀ N : ℕ,
        let u := C.trajectory s
        let v := C.rounded J s
        let base := fun D => R.pathSum h (u D) N
        let grid := fun D => R.pathSum h (v D) N
        let linear := fun D => R.linearTerm h (u D) (v D) N
        Integrable base R.stream ∧ Integrable grid R.stream ∧
        |(∫ D, base D ∂R.stream) - (N : ℝ)*C.c| ≤ B ∧
        (∫ D, linear D ∂R.stream) ≤ K*C.spacing J ∧
        (∫ D, grid D - base D ∂R.stream) ≤
          (∫ D, linear D ∂R.stream) + K'*(N : ℝ)*(C.spacing J)^2

open scoped Classical

/-- Fine meshes use the actual grid. Coarser meshes may use the fixed level U−a₀.
In either case the policy works from every finite physical start. -/
def dynamicUpperGoal : Prop :=
  R.ClosedDensities → ∀ (L : ℕ+) (h : ℝ) (C : R.Control L), R.Ready h C →
    ∃ (m : ℕ) (B K : ℝ), R.NegativeDrift C m ∧ 0 < B ∧ 0 < K ∧
      ∀ J : ℕ, 2 ≤ J →
        let fine := C.spacing J ≤ C.ρ/(m : ℝ)
        let levels := if fine then C.levels h J else {R.U h - R.edge L}
        levels.card ≤ J ∧ ∃ (z : Seed) (π : R.Policy L z), R.Safe levels π ∧
          ∀ ξ : R.Stock L, R.Valid ξ →
            let avg := upperAverage (R.N h ξ π)
            (fine → avg ≤ ENNReal.ofReal (C.c + B * (C.spacing J)^2)) ∧
            (¬ fine → avg = ENNReal.ofReal (R.receipt L h (R.edge L))) ∧
            R.gJ h J ξ ≤ avg ∧ avg ≤ ENNReal.ofReal (C.c + K / (J : ℝ)^2)

/-- Combine local estimates with the common witnesses. The constants are chosen
after fixing h and before both the list size and the physical start. -/
def rateWitnessGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → R.ClosedDensities → R.RightOf L fun h =>
    ∃ (C : R.Control L) (μ : Measure (R.Pair L)) (W : R.WordData C),
      R.Ready h C ∧ R.UniqueLaw h C μ ∧ R.Varying W ∧ R.RightConclusions h C.c μ ∧
      HasAC (R.targets h μ) ∧ ∃ l u : ℝ, 0 < l ∧ l < u ∧
        ∀ J : ℕ, 2 ≤ J → ∀ ξ : R.Stock L, R.Valid ξ →
          ENNReal.ofReal (C.c + l / (J : ℝ)^2) ≤ R.gJ h J ξ ∧
          R.gJ h J ξ ≤ ENNReal.ofReal (C.c + u / (J : ℝ)^2)

/-- Conversion to the ordinary real difference in (2.16). Finiteness is part of
the right side, so taking toReal cannot identify an infinite infimum with zero. -/
def rateFormGoal : Prop :=
  ∀ c l u : ℝ, 0 ≤ c → 0 < l → l < u → ∀ J : ℕ, 2 ≤ J → ∀ x : ℝ≥0∞,
    (ENNReal.ofReal (c + l / (J : ℝ)^2) ≤ x ∧ x ≤ ENNReal.ofReal (c + u / (J : ℝ)^2)) ↔
    x < ⊤ ∧ l * ((J : ℝ) ^ 2)⁻¹ ≤ x.toReal - c ∧ x.toReal - c ≤ u * ((J : ℝ) ^ 2)⁻¹

end OWMR.Retail
