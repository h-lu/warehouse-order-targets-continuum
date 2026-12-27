module

public import Obligations.Caps

/-! Two controlled histories and Proposition 5.5. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Localization of any putative constant, with the average of the fixed-coordinate problem. -/
def localizationGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → ∀ ε : ℝ, 0 < ε → R.RightOf L fun h =>
    ∀ (μ : Measure (R.Pair L)) (a : ℝ), R.Minimizes h μ → (∀ᵐ sa ∂μ, sa.2.2 = a) →
      a ∈ Ioo (-R.LA L) 0 ∧ a - R.edge L ∈ Ico 0 ε ∧
      ∃ b g, R.BestReceipt L h b ∧ R.Gain L h g ∧
        R.receipt L h b ≤ R.receipt L h a ∧ R.receipt L h a ≤ g ∧
        g ≤ R.receipt L h (R.edge L) ∧
        ∀ (c : ℝ) (V : R.State L → ℝ), R.FixedValue h a c V → c = g

/-- Iteration with the order coordinate fixed, even at zero orders. -/
def fixedWalk (a : ℝ) (f : R.State L → R.Vec) (s : R.State L)
    (D : ℕ → R.Vec) : ℕ → R.State L
  | 0 => s
  | k+1 =>
      let x := fixedWalk a f s D k
      R.nextState x (f x,a) (D k)

/-- State at date zero after L maximal demands followed by the date −1 demand u. -/
def beforeOrder (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (u : R.Vec) : R.State L :=
  let x := R.fixedWalk a f s (fun _ => R.A) L
  R.nextState x (f x,a) u

/-- Date L reached under a given prehistory and the common future D. -/
def atReceipt (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (u : R.Vec)
    (D : ℕ → R.Vec) : R.State L :=
  R.fixedWalk a f (R.beforeOrder a f s u) D L

/-- The unrestricted derivative in the required total, with the current tail held fixed. -/
def slopeM (h a : ℝ) (V : R.State L → ℝ) (s : R.State L) : ℝ :=
  deriv (R.fixedM h a V (R.tail s)) (R.front s)

/-- On the interval of small positive totals the cap cannot reduce the left slope.
Strict exclusion raises it strictly when the free slope is positive. -/
def capSlopeGoal : Prop :=
  ∀ (L : ℕ+) (h r e : ℝ), R.SmallOffset L h r e →
    let a := R.edge L + e
    ∀ (c : ℝ) (V : R.State L → ℝ) t l,
      R.FixedValue h a c V → R.Separable h a e V t → R.SmallSplits h a r e c V t l →
      ∀ s ∈ R.fixedSet L a, R.tail s ∈ R.generated L a → R.front s ∈ Ioo 0 r →
        R.front s < (∑ i, s.1 i) →
        DifferentiableAt ℝ (R.fixedM h a V (R.tail s)) (R.front s) →
        let slope := R.slopeM h a V s
        0 ≤ slope ∧ slope ≤ R.leftW h a V s ∧
          (0 < slope → ¬ l (R.tail s) (R.front s) ≤ s.1 → slope < R.leftW h a V s)

/-- Same warehouse coordinates in both receipts. A continuous law for the first
future total makes M_z differentiable at the common required total almost surely. -/
def sameReceiptGoal : Prop :=
  ∀ (L : ℕ+) (h r e : ℝ), R.SmallOffset L h r e →
    let a := R.edge L + e
    ∀ (c : ℝ) (V : R.State L → ℝ) f,
      R.FixedValue h a c V → R.FixedSelector h a c V f →
      ∀ s ∈ R.fixedSet L a, ∀ u ∈ R.box, 0 < (∑ i, u i) →
        let x := R.atReceipt a f s R.A
        let y := R.atReceipt a f s u
        R.back (R.beforeOrder a f s u) - a = (∑ i, u i) ∧
        Integrable (fun D => R.slopeM h a V (x D)) R.stream ∧
        (∀ᵐ D ∂R.stream,
          (x D).2 = (y D).2 ∧
          R.front (x D) = a + R.X L (fun j => D j.val) ∧
          R.tail (x D) ∈ R.generated L a ∧
          DifferentiableAt ℝ (R.fixedM h a V (R.tail (x D))) (R.front (x D)) ∧
          R.leftW h a V (x D) = R.slopeM h a V (x D) ∧
          R.rightW h a V (x D) = R.slopeM h a V (x D) ∧
          R.slopeM h a V (y D) ≤ R.leftW h a V (y D)) ∧
        (e = 0 → (∫ D, R.slopeM h a V (x D) ∂R.stream) - h =
          deriv (R.receipt L h) (R.edge L))

/-- The support word with a missing final component at a smallest store has
a whole neighborhood of strict exclusion for the smaller preceding demand. -/
def strictHistoryGoal : Prop :=
  ∀ (L : ℕ+) (h r e : ℝ), R.SmallOffset L h r e → 0 < e →
    let a := R.edge L + e
    ∀ (c : ℝ) (V : R.State L → ℝ) f t l,
      R.FixedValue h a c V → R.FixedSelector h a c V f →
      R.Separable h a e V t → R.SmallSplits h a r e c V t l → R.Room L h a e t l →
      ∀ s ∈ R.fixedSet L a, ∀ u ∈ interior R.box, (∑ i, u i) ∈ Ioo 0 (R.total - R.d - e) →
        let y := R.atReceipt a f s u
        ∃ (i : Fin R.n) (O : Set (Fin (L : ℕ) → R.Vec)),
          R.A i = R.d ∧ IsOpen O ∧ 0 < R.words L O ∧
          (fun j : Fin (L : ℕ) =>
            if j.val+1 = (L : ℕ) then Function.update R.A i 0 else R.A) ∈ O ∧
          ∀ᵐ D ∂R.stream, (fun j : Fin (L : ℕ) => D j.val) ∈ O →
            let b := R.front (y D)
            let ζ := R.tail (y D)
            (∑ k, t ζ k) < b ∧ b < r ∧ (y D).1 i < l ζ b i ∧
              0 < R.slopeM h a V (y D) ∧ R.slopeM h a V (y D) < R.leftW h a V (y D)

/-- Both histories obey neutrality at equal gains. This covers the e = 0 case
through the large-total history, and the strict inequality when e > 0. -/
def historyTestGoal : Prop :=
  ∀ (L : ℕ+) (h r e : ℝ), R.SmallOffset L h r e →
    let a := R.edge L + e
    ∀ (c : ℝ) (V Vₐ : R.State L → ℝ), R.Constructed h c V → R.Gain L h c →
      R.FixedValue h a c Vₐ →
        ∃ s ∈ R.fixedSet L a, ∀ f, R.FixedSelector h a c Vₐ f →
          (∀ u ∈ R.box, 0 < (∑ i, u i) →
            R.Neutral h a Vₐ (R.stream.map (R.atReceipt a f s u))) ∧
          (∫ D, R.slopeM h a Vₐ (R.atReceipt a f s R.A D) ∂R.stream) = h ∧
          (e = 0 → deriv (R.receipt L h) (R.edge L) = 0) ∧
          (0 < e → ∀ u ∈ interior R.box, (∑ i, u i) ∈ Ioo 0 (R.total - R.d - e) →
            h < ∫ D, R.leftW h a Vₐ (R.atReceipt a f s u D) ∂R.stream)

/-- No single p on all dates. The distinction from constancy on positive orders is essential. -/
def NoConstant (L : ℕ+) (h : ℝ) : Prop :=
  ∀ μ : Measure (R.Pair L), R.Minimizes h μ → ∀ a : ℝ, ¬ (∀ᵐ sa ∂μ, sa.2.2 = a)

/-- Proposition 5.5, under exactly (2.15) and the ordinary model hypotheses. -/
def nonconstantGoal : Prop :=
  ∀ L : ℕ+, R.Interior L → R.RightOf L (R.NoConstant L)

end OWMR.Retail
