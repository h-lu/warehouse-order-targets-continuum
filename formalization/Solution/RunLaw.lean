module

public import Solution.Deferral

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {F : Ω → R.Process L} {h B : ℝ} {C : R.Control L} {t N : ℕ}
  {μ : Measure (R.Pair L)}

structure RunLaw (R : Retail) {L : ℕ+} (ν : Measure Ω) (F : Ω → R.Process L) : Prop where
  meas : Measurable F
  lawful : R.Lawful (ν.map F)

namespace RunLaw
variable (H : R.RunLaw ν F)
include H

theorem path : ∀ᵐ ω ∂ν, ∀ t, (F ω t).2 ∈ R.box ∧ R.Reduced (F ω t).1.1 ∧
    R.Allowed (F ω t).1.1 (F ω t).1.2 ∧
    (F ω (t+1)).1.1 = R.nextState (F ω t).1.1 (F ω t).1.2 (F ω t).2 := by
  filter_upwards [ae_of_ae_map H.meas.aemeasurable (R.fresh_ae H.lawful.1),
    ae_of_ae_map H.meas.aemeasurable H.lawful.2] with ω hd hs t
  exact ⟨hd t,hs t⟩

theorem meas_pair (t : ℕ) : Measurable (fun ω => (F ω t).1) :=
  ((measurable_pi_apply t).comp H.meas).fst

theorem pair (t : ℕ) :
    MeasurePreserving (fun ω => (F ω t).1) ν (R.marginal (ν.map F) t) :=
  ⟨H.meas_pair t, by rw [marginal,Measure.map_map (measurable_pi_apply t).fst H.meas]; rfl⟩

theorem fresh (t : ℕ) : MeasurePreserving (fun ω => F ω t) ν
    ((ν.map (fun ω => (F ω t).1)).prod R.day) := by
  rw [(H.pair t).map_eq]
  exact (R.current_day H.lawful.1 t).comp ⟨H.meas,rfl⟩

theorem optimal (Hc : R.Prepared h C)
    (ha : ∀ᵐ ω ∂ν, ∀ t, (F ω t).1.2 = C.f (F ω t).1.1) :
    R.OptimalRun ν h C.c C.V (fun ω t => (F ω t).1) (fun ω t => (F ω t).2) := by
  refine ⟨H.fresh,?_⟩
  filter_upwards [H.path,ha] with ω hw hf t
  exact ⟨(hw t).1,(hw t).2.1,(hf t).symm ▸ Hc.opt (hw t).2.1,(hw t).2.2.2⟩

theorem meas_cost (h : ℝ) (t : ℕ) :
    Measurable (fun ω => R.cost h (F ω t).1.1 (F ω t).1.2) :=
  (R.cont_cost h).measurable.comp (H.meas_pair t)

theorem meas_sum (h : ℝ) (N : ℕ) : Measurable (fun ω => R.pathSum h (F ω) N) :=
  Finset.measurable_fun_sum _ fun t _ => H.meas_cost h t

theorem sum_nonneg (hh : h ∈ R.rates) (N : ℕ) :
    ∀ᵐ ω ∂ν, 0 ≤ R.pathSum h (F ω) N :=
  H.path.mono fun _ hw => Finset.sum_nonneg fun t _ =>
    R.cost_nonneg hh (hw t).2.2.1.1.1

theorem bundle_eq (h : ℝ) (N : ℕ) : R.bundle ν h (fun ω t => (F ω t).1) N =
    ∑ j ∈ Finset.range N, ∫⁻ ω, ENNReal.ofReal (R.cost h (F ω j).1.1 (F ω j).1.2) ∂ν :=
  lintegral_finsetSum _ fun t _ => (H.meas_cost h t).ennreal_ofReal

theorem process_eq (h : ℝ) (N : ℕ) :
    R.processCost h (ν.map F) N = R.bundle ν h (fun ω t => (F ω t).1) N := by
  unfold processCost
  rw [H.bundle_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold lawCost
  rw [← (H.pair t).map_eq,lintegral_map (R.cont_cost h).measurable.ennreal_ofReal
    (H.meas_pair t)]

theorem real_bundle (hh : h ∈ R.rates)
    (hi : Integrable (fun ω => R.pathSum h (F ω) N) ν) :
    R.bundle ν h (fun ω t => (F ω t).1) N =
      ENNReal.ofReal (∫ ω, R.pathSum h (F ω) N ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (H.sum_nonneg hh N)]
  exact lintegral_congr_ae (H.path.mono fun ω hw =>
    (ENNReal.ofReal_sum_of_nonneg (fun t _ => R.cost_nonneg hh (hw t).2.2.1.1.1)).symm)

end RunLaw
end OWMR.Retail
