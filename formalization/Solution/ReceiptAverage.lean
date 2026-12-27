module

public import Solution.Cesaro

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ}

def fixedCharge (l : ℕ) (h a : ℝ) (t : ℕ) (ω : z.Ω × (ℕ → R.Vec)) : ℝ :=
  R.m h (a + R.X l (fun j => ω.2 (t+j.val)))

theorem fixed_measurable (hh : h ∈ R.rates) (l : ℕ) (a : ℝ) (t : ℕ) :
    Measurable (R.fixedCharge (z := z) l h a t) :=
  (R.cont_m hh).measurable.comp (measurable_const.add ((R.cont_X l).measurable.comp
    (show Measurable (fun ω : z.Ω × (ℕ → R.Vec) => fun j : Fin l => ω.2 (t+j.val)) by fun_prop)))

theorem window_law (z : Seed) (l t : ℕ) :
    MeasurePreserving (fun ω : z.Ω × (ℕ → R.Vec) => fun j : Fin l => ω.2 (t+j.val))
      (R.experiment z) (R.words l) :=
  (show MeasurePreserving (fun D : ℕ → R.Vec => fun j : Fin l => D j.val)
    R.stream (R.words l) from ⟨by fun_prop,R.stream_words Fin.val_injective⟩).comp
      (R.future_law z t)

theorem fixed_mean (hh : h ∈ R.rates) (l : ℕ) (a : ℝ) (t : ℕ) :
    (∫ ω, R.fixedCharge l h a t ω ∂R.experiment z) = R.receipt l h a := by
  rw [receipt,← (R.window_law z l t).map_eq]
  exact (integral_map (R.window_law z l t).measurable.aemeasurable
    ((R.cont_m hh).comp (continuous_const.add (R.cont_X l))).aestronglyMeasurable).symm

theorem average_receipt (hh : h ∈ R.rates) (l : ℕ) (a : ℝ)
    {f : ℕ → z.Ω × (ℕ → R.Vec) → ℝ} {F : z.Ω × (ℕ → R.Vec) → ℝ}
    (hm : ∀ t, Measurable (f t)) (hF : Integrable F (R.experiment z))
    (hb : ∀ᵐ ω ∂R.experiment z, ∀ t, 0 ≤ f t ω ∧ f t ω ≤ F ω)
    (he : ∀ᵐ ω ∂R.experiment z, ∀ᶠ t in atTop, f (t+l) ω = R.fixedCharge l h a t ω) :
    upperAverage (fun T => ∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (f t ω) ∂R.experiment z) =
      ENNReal.ofReal (R.receipt l h a) := by
  obtain ⟨C,hC⟩ := (R.wordBox_compact l).exists_bound_of_continuousOn
    ((R.cont_m hh).comp (continuous_const (y := a) |>.add (R.cont_X l))).continuousOn
  have hfb (t : ℕ) : ∀ᵐ ω ∂R.experiment z, ‖f t ω‖ ≤ F ω :=
    hb.mono fun _ hω => (Real.norm_of_nonneg (hω t).1).le.trans (hω t).2
  refine average_by_integral (fun t => hF.mono' (hm t).aestronglyMeasurable (hfb t))
    (fun t => hb.mono fun _ hω => (hω t).1) hm ((tendsto_add_atTop_iff_nat l).mp ?_)
  exact tendsto_by_agreement (fun t => hm (t+l)) (R.fixed_measurable hh l a) hF
    (integrable_const C) (fun t => hfb (t+l))
    (fun t => (R.experiment_ae z).mono fun ω hω => hC _ (fun j => hω (t+j.val))) he
    (R.fixed_mean hh l a)

theorem plan_sum (h : ℝ) (s : R.State L) (π : R.Plan L z) (T : ℕ) :
    R.planTotal h s π T =
      ∑ t ∈ Finset.range T, R.lawCost h (R.marginal (R.induced s π) t) := by
  unfold planTotal
  let g := fun t ω => ENNReal.ofReal (R.cost h (R.path s π ω t).1 (R.path s π ω t).2)
  have hg : ∀ t, Measurable (g t) := fun t =>
    ((R.cont_cost h).measurable.comp (R.measurable_path s π t)).ennreal_ofReal
  rw [lintegral_finsetSum (f := g) _ (fun t _ => hg t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he : R.marginal (R.induced s π) t = (R.experiment z).map (fun ω => R.path s π ω t) :=
    Measure.map_map (measurable_pi_apply t).fst
      (R.record_map (f := R.path s π) (R.path_adapted s π))
  rw [he]
  exact (lintegral_map (R.cont_cost h).measurable.ennreal_ofReal
    (R.measurable_path s π t)).symm

theorem free_lower (hh : h ∈ R.rates) {a : ℝ} (ha : R.BestReceipt L h a)
    {s : R.State L} {π : R.Plan L z} (hπ : R.Follows R.PhysicalState R.Free s π) :
    ENNReal.ofReal (R.receipt L h a) ≤ lowerAverage (R.planTotal h s π) := by
  refine lower_by_sums (k := L) (R.plan_sum h s π) fun t => ?_
  rw [((R.receiptAccounting_proof L h hh a ha).2 _ (R.induced_free hπ) t).2.2]
  exact le_add_right le_rfl

end OWMR.Retail
