module

public import Obligations.Upper
public import Obligations.Supplement

/-! Open research tasks. All component propositions and all assembly steps are themselves
obligations. None are postulates. The four standalone Challenge types have no dependency
on this file, or on any supporting proposition declared in this directory. -/

@[expose] public section
set_option autoImplicit false

namespace OWMR.Tasks
open Retail

/-- Distribution, marginal costs, the admissible threshold set and the scalar receipt optimum. -/
def analytic (R : Retail) : Prop :=
  R.distributionGoal ∧
  R.quantileGoal ∧
  R.poolingGoal ∧
  R.thresholdGoal ∧
  R.scalarGoal ∧
  R.receiptGoal

/-- Causal realization, time shift and transformation of arbitrary feasible policies. -/
def physical (R : Retail) : Prop :=
  R.informationGoal ∧
  R.realizationGoal ∧
  R.lawValueGoal ∧
  R.reducedRealizationGoal ∧
  R.stationaryGoal ∧
  R.timingGoal ∧
  R.conditionalShiftGoal ∧
  R.sandwichGoal ∧
  R.coordinatesGoal ∧
  R.simulationGoal ∧
  R.clippingGoal

/-- Dynamic relaxation, attainment under the sign test and the strict obstruction. -/
def balance (R : Retail) : Prop :=
  R.receiptAccountingGoal ∧
  R.freeValueGoal ∧
  R.restartGoal ∧
  R.fitGoal ∧
  R.incompatibleGoal ∧
  R.physicalBalanceGoal

/-- Expected occupations, random starts and compactification of lists. -/
def occupation (R : Retail) : Prop :=
  R.windowBoundGoal ∧
  R.occupationGoal ∧
  R.physicalOccupationGoal ∧
  R.listSequenceGoal ∧
  R.escapingLevelsGoal ∧
  R.listOccupationGoal

/-- Construction and verification of the equation for arbitrary rates. -/
def value (R : Retail) : Prop :=
  R.growthGoal ∧
  R.postponementGoal ∧
  R.compactChoiceGoal ∧
  R.selectorGoal ∧
  R.finiteValueGoal ∧
  R.discountGoal ∧
  R.discountBoundsGoal ∧
  R.boundaryComparisonGoal ∧
  R.spanGoal ∧
  R.slackGoal ∧
  R.equationGoal ∧
  R.selectorEntryGoal ∧
  R.verificationGoal ∧
  R.valueGoal

/-- Compact states, threshold decisions, reset and uniqueness. -/
def feedback (R : Retail) : Prop :=
  R.compactStatesGoal ∧
  R.staticGoal ∧
  R.waitingGoal ∧
  R.boundaryValueGoal ∧
  R.limitingGoal ∧
  R.resetGoal ∧
  R.readyGoal ∧
  R.coalescenceGoal ∧
  R.uniquenessGoal

/-- Fixed coordinate, neutral perturbation, cap corrections and two histories. -/
def fixed (R : Retail) : Prop :=
  R.fixedValueGoal ∧
  R.fixedIdentityGoal ∧
  R.neutralGoal ∧
  R.offsetGoal ∧
  R.singleCapGoal ∧
  R.separabilityGoal ∧
  R.roomGoal ∧
  R.localizationGoal ∧
  R.capSlopeGoal ∧
  R.sameReceiptGoal ∧
  R.strictHistoryGoal ∧
  R.historyTestGoal ∧
  R.nonconstantGoal

/-- Positive-order variation and passage back to the physical infimum. -/
def words (R : Retail) : Prop :=
  R.segmentGoal ∧
  R.wordGoal ∧
  R.intervalGoal ∧
  R.strictListGoal ∧
  R.transitionWitnessGoal

/-- Causal comparison, rectangle mass, skips and the lower bound. -/
def lower (R : Retail) : Prop :=
  R.couplingGoal ∧
  R.curvatureGoal ∧
  R.deferralGoal ∧
  R.midpointGoal ∧
  R.energyGoal ∧
  R.interpolationGoal ∧
  R.massGoal ∧
  R.componentGoal ∧
  R.averageOrderGoal ∧
  Retail.distanceGoal ∧
  R.skipGoal ∧
  R.dynamicLowerGoal

/-- Feasible perturbation and grid construction. The last obligation also collects both estimates. -/
def upper (R : Retail) : Prop :=
  R.gridGoal ∧
  R.secondMomentGoal ∧
  R.perturbationGoal ∧
  R.reverseGoal ∧
  R.linearGoal ∧
  R.gridEntryGoal ∧
  R.finiteGridGoal ∧
  R.dynamicUpperGoal ∧
  Retail.rateFormGoal ∧
  R.rateWitnessGoal

/-- Independent supplement, rare events and integration with the normalized simplex law. -/
def lead (R : Retail) : Prop :=
  R.shortfallGoal ∧
  R.rootGoal ∧
  R.rareBoundGoal ∧
  R.concentrationGoal ∧
  R.inverseDensityGoal ∧
  R.thresholdEquivalentGoal ∧
  R.discardedGoal ∧
  Retail.betaSliceGoal ∧
  R.simplexGoal ∧
  R.dirichletGoal ∧
  R.ratioGoal ∧
  R.ratioIntegralGoal ∧
  R.ratioLimitGoal ∧
  R.gammaEquivalentGoal

/-- All supporting conclusions, one instance at a time, with all leads still quantified. -/
def supporting : Prop :=
  ∀ R : Retail, analytic R ∧ physical R ∧ balance R ∧ occupation R ∧ value R ∧
    feedback R ∧ fixed R ∧ words R ∧ lower R ∧ upper R ∧ lead R

/-- The gain with arbitrary physical starts must be shared by the relaxation comparison. -/
def assembleBalance : Prop :=
  (∀ R : Retail, analytic R ∧ physical R ∧ balance R ∧ occupation R ∧ value R) →
    proposition_3_1_goal

/-- Combine the closed lower side with the common witnesses to the right. -/
def assembleTransition : Prop :=
  proposition_3_1_goal → (∀ R : Retail, R.thresholdGoal ∧ R.transitionWitnessGoal) →
    theorem_2_3_goal

/-- Identify the same unique joint law and combine both bounds in one neighborhood. -/
def assembleRate : Prop :=
  (∀ R : Retail, R.rateWitnessGoal) → theorem_2_4_goal

/-- Assemble the independent result, with the printed nesting of the density hypotheses. -/
def assembleSupplement : Prop :=
  (∀ R : Retail, analytic R ∧ lead R) → supplement_proposition_1_goal

/-- Completion includes all supporting results and each final implication.
Proof terms for the four resulting unconditional targets still belong in Solution. -/
def allTasks : Prop :=
  supporting ∧ assembleBalance ∧ assembleTransition ∧ assembleRate ∧ assembleSupplement

end OWMR.Tasks
