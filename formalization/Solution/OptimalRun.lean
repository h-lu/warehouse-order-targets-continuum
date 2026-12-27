module

public import Solution.ShiftDate

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {X : Type} [MeasurableSpace X] {ν : Measure X}
  {h c : ℝ} {V : R.State L → ℝ} {x : X → ℕ → R.Pair L} {D : X → ℕ → R.Vec}

def bundle (ν : Measure X) (h : ℝ) (x : X → ℕ → R.Pair L) (T : ℕ) :=
  ∫⁻ ω, ∑ j ∈ Finset.range T, ENNReal.ofReal (R.cost h (x ω j).1 (x ω j).2) ∂ν

structure OptimalRun (ν : Measure X) (h c : ℝ) (V : R.State L → ℝ)
    (x : X → ℕ → R.Pair L) (D : X → ℕ → R.Vec) : Prop where
  fresh : ∀ t, MeasurePreserving (fun ω => (x ω t,D ω t)) ν
    ((ν.map (fun ω => x ω t)).prod R.day)
  path : ∀ᵐ ω ∂ν, ∀ t, D ω t ∈ R.box ∧ R.Reduced (x ω t).1 ∧
    R.Optimal h c V (x ω t).1 (x ω t).2 ∧
    (x ω (t+1)).1 = R.nextState (x ω t).1 (x ω t).2 (D ω t)

namespace Equation
variable {R} {P : ℝ} {M S K : ℝ → ℝ}
  (H : R.Equation h c V P M S K)
include H

theorem test : R.TestValue V :=
  ⟨measurable_patch (R.closed_reduced _) (R.local_continuous H.2.2.2.1).lowerSemicontinuousOn,
    H.1.2.2.1,(R.bellman_stage H.1.2.1).integrable⟩

theorem state_cost {s : R.State L} (hs : R.Reduced s) {B : ℝ} (hb : ‖s‖ ≤ B) :
    V s ≤ S B := ((H.2.2.2.1 B ((norm_nonneg _).trans hb)).2.2.1 _ hs
      ((norm_snd_le _).trans hb)).2

end Equation

namespace OptimalRun
variable {R} (H : R.OptimalRun ν h c V x D)
  {P B : ℝ} {M S K : ℝ → ℝ}
include H

theorem bounded (he : R.Equation h c V P M S K)
    (hB : ∀ᵐ ω ∂ν, ‖(x ω 0).1‖ ≤ B) :
    ∀ᵐ ω ∂ν, ∀ t, ‖x ω t‖ ≤ R.pathBound L P M B := by
  filter_upwards [H.path,hB] with ω hω hb
  have hc : R.Controlled P M (D ω) (x ω) :=
    ⟨fun t => (hω t).1,fun t => (hω t).2.2.2,fun t => (hω t).2.1,
      fun t => (hω t).2.2.1.1,fun t => he.2.2.2.2 _ (hω t).2.1 _ (hω t).2.2.1⟩
  exact hc.norm hb

variable [IsProbabilityMeasure ν]

theorem integrable (he : R.Equation h c V P M S K)
    (hB : ∀ᵐ ω ∂ν, ‖(x ω 0).1‖ ≤ B) (t : ℕ) :
    Integrable (fun ω => V (x ω t).1) ν ∧
    (∫ ω, V (x ω t).1 ∂ν) ∈ Icc 0 (S (R.pathBound L P M B)) := by
  have hm : AEStronglyMeasurable (fun ω => R.patch V (x ω t).1) ν := (he.test.meas.comp (H.fresh t).measurable.fst.fst).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun ω => V (x ω t).1) ν :=
    hm.congr (H.path.mono fun _ h => R.patch_eq _ (h t).2.1)
  have hl := H.path.mono fun ω h => he.test.nonneg _ (h t).2.1
  have hu : ∀ᵐ ω ∂ν, V (x ω t).1 ≤ S (R.pathBound L P M B) := by
    filter_upwards [H.path,H.bounded he hB] with ω h hb
    exact he.state_cost (h t).2.1 ((norm_fst_le _).trans (hb _))
  have hi := (integrable_const _).mono' hm' ((hl.and hu).mono fun _ h =>
    (abs_of_nonneg h.1).le.trans h.2)
  exact ⟨hi,integral_nonneg_of_ae hl,mean_le hi hu⟩

theorem one (hh : h ∈ R.rates) (hc : 0 ≤ c) (hv : R.TestValue V) (t : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (R.cost h (x ω t).1 (x ω t).2) ∂ν) +
    (∫⁻ ω, ENNReal.ofReal (V (x ω (t+1)).1) ∂ν) =
      ENNReal.ofReal c + ∫⁻ ω, ENNReal.ofReal (V (x ω t).1) ∂ν := by
  let f := fun q : R.Pair L => fun d => ENNReal.ofReal (R.patch V (R.nextState q.1 q.2 d))
  have hf : Measurable (Function.uncurry f) :=
    (hv.meas.comp R.cont_nextState.measurable).ennreal_ofReal
  have he := fresh_test (H.fresh t) MeasurableSet.univ f hf
  rw [preimage_univ,Measure.restrict_univ] at he
  have he' : (∫⁻ ω, ENNReal.ofReal (V (x ω (t+1)).1) ∂ν) =
      ∫⁻ ω, ∫⁻ d, f (x ω t) d ∂R.day ∂ν := by
    refine Eq.trans (lintegral_congr_ae (H.path.mono fun ω hω => ?_)) he
    unfold f
    rw [← (hω t).2.2.2,R.patch_eq _ (hω (t+1)).2.1]
  have hm : Measurable (fun ω => ENNReal.ofReal (R.cost h (x ω t).1 (x ω t).2)) :=
    ((R.cont_cost h).measurable.comp (H.fresh t).measurable.fst).ennreal_ofReal
  rw [he',← lintegral_add_left hm]
  have hconst : ENNReal.ofReal c = ∫⁻ _ : X, ENNReal.ofReal c ∂ν := by simp
  rw [hconst,← lintegral_add_left measurable_const]
  refine lintegral_congr_ae (H.path.mono fun ω hω => ?_)
  have q := (hω t).2.2.1
  have hp := R.dp_ofReal hv hh zero_le_one (hω t).2.1 q.1 zero_le_one
  rw [one_mul,← R.objective_dp,← q.2,ENNReal.ofReal_add hc
    (hv.nonneg _ (hω t).2.1)] at hp
  simpa only [one_mul,f] using hp.symm

end OptimalRun
end OWMR.Retail
