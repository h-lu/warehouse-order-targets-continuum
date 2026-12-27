module

public import Solution.RunLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {F : Ω → R.Process L} {h B : ℝ} {C : R.Control L} {t N : ℕ}
  {μ : Measure (R.Pair L)}

namespace RunLaw
variable [IsProbabilityMeasure ν] (H : R.RunLaw ν F) (P : R.Prepared h C)
include H P

theorem one_le (t : ℕ) :
    ENNReal.ofReal C.c + (∫⁻ ω, ENNReal.ofReal (C.V (F ω t).1.1) ∂ν) ≤
    (∫⁻ ω, ENNReal.ofReal (R.cost h (F ω t).1.1 (F ω t).1.2) ∂ν) +
    (∫⁻ ω, ENNReal.ofReal (C.V (F ω (t+1)).1.1) ∂ν) := by
  have hv := P.eqn.test
  let f := fun q : R.Pair L => fun d => ENNReal.ofReal (R.patch C.V (R.nextState q.1 q.2 d))
  have hf : Measurable (Function.uncurry f) :=
    (hv.meas.comp R.cont_nextState.measurable).ennreal_ofReal
  have he := fresh_test (H.fresh t) MeasurableSet.univ f hf
  rw [preimage_univ,Measure.restrict_univ] at he
  have he' : (∫⁻ ω, ENNReal.ofReal (C.V (F ω (t+1)).1.1) ∂ν) =
      ∫⁻ ω, ∫⁻ d, f (F ω t).1 d ∂R.day ∂ν := by
    refine Eq.trans (lintegral_congr_ae (H.path.mono fun ω hω => ?_)) he
    unfold f
    rw [← (hω t).2.2.2,R.patch_eq _ (hω (t+1)).2.1]
  rw [he',← lintegral_add_left (H.meas_cost h t).ennreal_ofReal]
  have hconst : ENNReal.ofReal C.c = ∫⁻ _ : Ω, ENNReal.ofReal C.c ∂ν := by simp
  rw [hconst,← lintegral_add_left measurable_const]
  refine lintegral_mono_ae (H.path.mono fun ω hω => ?_)
  have hs := (hω t).2.1
  have ha := (hω t).2.2.1
  have hp := R.dp_ofReal hv P.rate zero_le_one hs ha zero_le_one
  rw [one_mul,← R.objective_dp] at hp
  rw [← ENNReal.ofReal_add P.eqn.2.1 (hv.nonneg _ hs)]
  exact (ENNReal.ofReal_le_ofReal (P.bellman.1 _ hs _ ha).2).trans
    (by simpa only [one_mul,f] using hp.le)

theorem telescope_le (T : ℕ) :
    (T:ℝ≥0∞) * ENNReal.ofReal C.c + (∫⁻ ω, ENNReal.ofReal (C.V (F ω 0).1.1) ∂ν) ≤
      R.bundle ν h (fun ω t => (F ω t).1) T +
        (∫⁻ ω, ENNReal.ofReal (C.V (F ω T).1.1) ∂ν) := by
  induction T with
  | zero => simp [H.bundle_eq]
  | succ T ih =>
    rw [H.bundle_eq,Finset.sum_range_succ,← H.bundle_eq,add_assoc]
    refine le_trans ?_ (add_le_add_right (H.one_le P T) _)
    rw [add_left_comm,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * _),add_assoc]
    exact add_le_add_right ih _

theorem value_int (hb : ∀ᵐ ω ∂ν, ‖(F ω t).1.1‖ ≤ B) :
    Integrable (fun ω => C.V (F ω t).1.1) ν := by
  have hm := P.eqn.test.meas.comp (H.meas_pair t).fst
  refine (integrable_const (C.S B)).mono' (hm.aestronglyMeasurable.congr
    (H.path.mono fun _ hw => R.patch_eq _ (hw t).2.1)) ?_
  filter_upwards [hb,H.path] with ω hw hs
  rw [Real.norm_eq_abs,abs_of_nonneg (P.eqn.test.nonneg _ (hs t).2.1)]
  exact P.eqn.state_cost (hs t).2.1 hw

theorem path_int (N : ℕ) (hb : ∀ᵐ ω ∂ν, ∀ t, ‖(F ω t).1.1‖ ≤ B) :
    Integrable (fun ω => R.pathSum h (F ω) N) ν := by
  refine integrable_finsetSum _ fun t _ => (integrable_const (R.refCost h + R.slope h * B)).mono'
    (H.meas_cost h t).aestronglyMeasurable ?_
  filter_upwards [hb,H.path] with ω hw hs
  rw [Real.norm_eq_abs,abs_of_nonneg (R.cost_nonneg P.rate (hs t).2.2.1.1.1)]
  exact (R.cost_state_bound P.rate (hs t).2.1 (hs t).2.2.1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hw t) (R.slope_nonneg P.rate)) _)

end RunLaw
end OWMR.Retail
