module

public import Statement

/-! Marginals, pooling, the scalar optimum and the two sides of the threshold. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail
variable (R : Retail) {L : ℕ+} {z : Seed}

/-- Compact support of full words, including words of length zero. -/
def wordBox (t : ℕ) : Set (Fin t → R.Vec) := {w | ∀ j, w j ∈ R.box}

/-- Prices common to all individual supports of marginal costs. -/
def prices : Set ℝ := Icc (-R.Pmin) R.Hmin

/-- Distributional input to (2.5), (2.13), and (3.1). -/
def distributionGoal : Prop :=
  0 < R.d ∧ R.d < R.total ∧ 0 < R.Pmin ∧ 0 < R.Hmin ∧
  R.day.support = R.box ∧
  (∀ j, IsProbabilityMeasure (R.words j) ∧ (R.words j).support = R.wordBox j ∧
    (0 < j → NoAtoms ((R.words j).map (R.X j)) ∧
      ((R.words j).map (R.X j)).support = Icc 0 ((j : ℝ) * R.total))) ∧
  ∀ i, IsProbabilityMeasure (R.retailLaw i) ∧ NoAtoms (R.retailLaw i) ∧
    (R.retailLaw i).support = Icc 0 (R.endpoint i) ∧ Continuous (R.F i) ∧
    StrictMonoOn (R.F i) (Icc 0 (R.endpoint i)) ∧
    R.F i 0 = 0 ∧ R.F i (R.endpoint i) = 1

/-- Retail loss and inverse CDF, including the smallest minimizer on an endpoint ray. -/
def quantileGoal : Prop :=
  ∀ i, let dom := Icc (-R.P i) (R.H i)
       (∀ y, Integrable (fun z => R.loss i (y-z)) (R.retailLaw i) ∧
         0 ≤ R.Gi i y ∧ HasDerivAt (R.Gi i) ((R.H i + R.P i) * R.F i y - R.P i) y) ∧
       ConvexOn ℝ univ (R.Gi i) ∧ StrictConvexOn ℝ (Icc 0 (R.endpoint i)) (R.Gi i) ∧
       Tendsto (R.Gi i) (cocompact ℝ) atTop ∧ ContinuousOn (R.u i) dom ∧
       StrictMonoOn (R.u i) dom ∧ R.u i (-R.P i) = 0 ∧ R.u i (R.H i) = R.endpoint i ∧
       (∀ l ∈ dom, R.u i l ∈ Icc 0 (R.endpoint i) ∧
         R.F i (R.u i l) = (R.P i + l) / (R.P i + R.H i) ∧ deriv (R.Gi i) (R.u i l) = l) ∧
       ∀ h ∈ R.rates, (∀ y, R.Gi i (R.u i h) - h * R.u i h ≤ R.Gi i y - h * y ∧
         (R.Gi i (R.u i h) - h * R.u i h = R.Gi i y - h * y → R.u i h ≤ y)) ∧
         ConvexOn ℝ univ (R.phi h i) ∧ StrictMonoOn (R.phi h i) (Ici 0) ∧
         StrictConvexOn ℝ (Icc 0 (R.u i h)) (R.phi h i) ∧ R.phi h i 0 = 0 ∧
         (∀ v, 0 ≤ R.phi h i v ∧
           HasDerivAt (R.phi h i) (h - deriv (R.Gi i) (R.u i h - v)) v)

/-- A minimizing assignment of a fixed sum of retail positions. -/
def Pooled (y : ℝ) (x : R.Vec) : Prop :=
  (∑ i, x i) = y ∧ ∑ i, R.Gi i (x i) = R.G y

/-- Attainment, common slopes, marginal inversion and the two outer linear rays. -/
def poolingGoal : Prop :=
  let lo := R.U (-R.Pmin)
  let hi := R.U R.Hmin
  ContinuousOn R.U R.prices ∧ StrictMonoOn R.U R.prices ∧
  ConvexOn ℝ univ R.G ∧ Differentiable ℝ R.G ∧ Continuous (deriv R.G) ∧
  StrictMonoOn (deriv R.G) (Icc lo hi) ∧
  (∀ y, (∃ x, R.Pooled y x) ∧ deriv R.G y ∈ R.prices ∧
    (∀ x : R.Vec, (∑ i, x i) = y → R.G y ≤ ∑ i, R.Gi i (x i)) ∧
    (∀ x, R.Pooled y x → ∀ i, deriv (R.Gi i) (x i) = deriv R.G y) ∧
    (y ≤ lo → R.G y = R.G lo - R.Pmin * (y-lo) ∧ deriv R.G y = -R.Pmin) ∧
    (hi ≤ y → R.G y = R.G hi + R.Hmin * (y-hi) ∧ deriv R.G y = R.Hmin)) ∧
  ∀ l ∈ R.prices, deriv R.G (R.U l) = l ∧ R.Pooled (R.U l) (fun i => R.u i l) ∧
    ∀ x, R.Pooled (R.U l) x → x = fun i => R.u i l

/-- The threshold set is closed on its right even if the upper endpoint binds strictly. -/
def thresholdGoal : Prop :=
  ∀ L : ℕ, 0 < L →
    (0 < R.words L {w | R.Z L w = 0}) ∧ (0 < R.words L {w | 0 < R.Z L w}) ∧
    (∀ h ∈ Icc 0 R.Hmin, Integrable (fun w => deriv R.G (R.U h - R.Z L w)) (R.words L)) ∧
    ContinuousOn (R.B L) (Icc 0 R.Hmin) ∧ StrictMonoOn (R.B L) (Icc 0 R.Hmin) ∧
    R.B L 0 < 0 ∧ R.threshold L ∈ R.rates ∧ R.cutoffSet L = Ioc 0 (R.threshold L) ∧
    R.B L (R.threshold L) ≤ 0 ∧ (R.threshold L < R.Hmin → R.B L (R.threshold L) = 0)

/-- The nonnegative minimizing splits used by the relaxation. -/
def Split (h b : ℝ) (v : R.Vec) : Prop :=
  0 ≤ v ∧ b ≤ (∑ i, v i) ∧ R.allocationCost h b v = R.m h b

/-- Positive deficit at the zero of the one-date derivative. -/
def turn (h : ℝ) : ℝ := R.U h - R.U 0

/-- Scalar cost without shipment caps. Total-only minimization still covers signed splits. -/
def scalarGoal : Prop :=
  ∀ h ∈ R.rates,
    (∀ b, (∀ v : R.Vec, b ≤ (∑ i, v i) → R.m h b ≤ R.allocationCost h b v) ∧
      (∀ v, R.Split h b v → (∑ i, v i) = max b 0) ∧
      R.m h b = R.G (R.U h - max b 0) + h * max (-b) 0 ∧ 0 ≤ R.m h b ∧
      HasDerivAt (R.m h) (-deriv R.G (R.U h - max b 0)) b) ∧
    ConvexOn ℝ univ (R.m h) ∧ Tendsto (R.m h) (cocompact ℝ) atTop ∧
    0 < R.turn h ∧ deriv (R.m h) (R.turn h) = 0 ∧
    StrictMonoOn (deriv (R.m h)) (Icc 0 (R.U h - R.U (-R.Pmin))) ∧
    ∃ l : ℝ → R.Vec, Measurable l ∧ (∀ b, R.Split h b (l b)) ∧
      (∀ b ≤ R.turn h, ∀ v, R.Split h b v → v = l b) ∧
      ∀ i, StrictMonoOn (fun b => l b i) (Icc 0 (R.turn h))

/-- Receipt cost, its unique minimizer and the sign test (3.2). -/
def receiptGoal : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ h ∈ R.rates,
    ConvexOn ℝ univ (R.receipt L h) ∧ Tendsto (R.receipt L h) (cocompact ℝ) atTop ∧
    (∀ a, Integrable (fun w => R.m h (a + R.X L w)) (R.words L) ∧
      Integrable (fun w => deriv (R.m h) (a + R.X L w)) (R.words L) ∧
      0 ≤ R.receipt L h a ∧ HasDerivAt (R.receipt L h)
        (∫ w, deriv (R.m h) (a + R.X L w) ∂R.words L) a) ∧
    deriv (R.receipt L h) (R.edge L) = -R.B L h ∧
    ∃ a, R.BestReceipt L h a ∧ (∀ x, deriv (R.receipt L h) x = 0 ↔ x = a) ∧
      a < R.turn h ∧ R.turn h < a + (L : ℝ) * R.total ∧
      (a ≤ R.edge L ↔ h ≤ R.threshold L) ∧
      (a = R.edge L ↔ R.B L h = 0)

end OWMR.Retail
