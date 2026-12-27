module

public import Solution.FirstMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped BoundedContinuousFunction

variable (R : Retail) {L : ℕ+} {Q : Measure (R.Process L)}

theorem current_day (hf : R.Fresh Q) (t : ℕ) :
    MeasurePreserving (fun u => u t) Q ((R.marginal Q t).prod R.day) := by
  have := hf.1
  have h := joint_image (R.fresh_day hf t) measurable_snd
  exact h

theorem next_law (hf : R.FreeLaw Q) (t : ℕ) :
    ((R.marginal Q t).prod R.day).map (fun q => R.nextState q.1.1 q.1.2 q.2) =
      (R.marginal Q (t+1)).fst := by
  rw [← (R.current_day hf.1 t).map_eq,Measure.map_map R.cont_nextState.measurable
    (R.current_day hf.1 t).measurable,marginal,Measure.fst,Measure.map_map measurable_fst
    (measurable_pi_apply (t+1)).fst]
  exact Measure.map_congr (hf.2.mono fun _ hu => (hu t).2.2.symm)

def transition (f : R.State L →ᵇ ℝ) (q : R.Pair L) : ℝ :=
  ∫ D, f (R.nextState q.1 q.2 D) ∂R.day

theorem cont_transition (f : R.State L →ᵇ ℝ) : Continuous (R.transition f) := by
  exact continuous_of_dominated (bound := fun _ => ‖f‖)
    (fun q => (f.continuous.comp (R.cont_nextState.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const _) (Eventually.of_forall fun D =>
      f.continuous.comp (R.cont_nextState.comp (continuous_id.prodMk continuous_const)))

theorem norm_transition (f : R.State L →ᵇ ℝ) (q : R.Pair L) : ‖R.transition f q‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := R.day)
    (f := fun D => f (R.nextState q.1 q.2 D)) (C := ‖f‖)
    (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  simpa [transition] using h

def kernelTest (f : R.State L →ᵇ ℝ) : R.Pair L →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨R.transition f,R.cont_transition f⟩ (‖f‖ + ‖f‖)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (add_le_add (R.norm_transition f x) (R.norm_transition f y)))

def projTest (f : R.State L →ᵇ ℝ) : R.Pair L →ᵇ ℝ :=
  f.compContinuous ⟨Prod.fst,continuous_fst⟩

def changeTest (f : R.State L →ᵇ ℝ) : R.Pair L →ᵇ ℝ := R.kernelTest f - R.projTest f

theorem transition_mean (μ : Measure (R.Pair L)) [IsFiniteMeasure μ] (f : R.State L →ᵇ ℝ) :
    (∫ q, R.kernelTest f q ∂μ) =
      ∫ s, f s ∂(μ.prod R.day).map (fun q => R.nextState q.1.1 q.1.2 q.2) := by
  rw [integral_map R.cont_nextState.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod]
  · rfl
  exact (f.compContinuous ⟨_,R.cont_nextState⟩).integrable _

theorem change_mean (μ : Measure (R.Pair L)) [IsFiniteMeasure μ] (f : R.State L →ᵇ ℝ) :
    (∫ q, R.changeTest f q ∂μ) =
      (∫ s, f s ∂(μ.prod R.day).map (fun q => R.nextState q.1.1 q.1.2 q.2)) -
      ∫ s, f s ∂μ.fst := by
  change (∫ q, R.kernelTest f q - R.projTest f q ∂μ) = _
  rw [integral_sub ((R.kernelTest f).integrable μ) ((R.projTest f).integrable μ),
    R.transition_mean,Measure.fst,integral_map measurable_fst.aemeasurable
      f.continuous.aestronglyMeasurable]
  rfl

end OWMR.Retail
