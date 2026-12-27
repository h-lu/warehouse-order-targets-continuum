module

public import Solution.Table

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
variable (R : Retail)

instance prob_short (i : Fin R.n) : IsProbabilityMeasure (R.shortfall i) := by
  unfold shortfall
  infer_instance

theorem positive_shortfall (i : Fin R.n) : ∀ᵐ y ∂R.shortfall i, 0 < y := by
  have h : ∀ᵐ x ∂(R.demand i : Measure ℝ), x ∈ Icc 0 (R.A i) := by
    rw [← R.full i]
    exact Measure.support_mem_ae
  refine ae_map_iff (by fun_prop) measurableSet_Ioi |>.mpr ?_
  filter_upwards [h,ae_avoid (R.A i)] with x hx hx'
  exact sub_pos.mpr (lt_of_le_of_ne hx.2 hx')

theorem small_shortfall {r : ℝ} (hr : 0 < r) (i : Fin R.n) :
    0 < (R.shortfall i).real (Iic r) := by
  have h : R.A i ∈ (R.demand i : Measure ℝ).support := by
    rw [R.full]
    exact ⟨R.A_nonneg i,le_rfl⟩
  have ht := support_image_mem (f := fun x => R.A i - x) (by fun_prop) (by fun_prop) h
  rw [sub_self] at ht
  exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp ht _
    (Iic_mem_nhds hr)).ne' (measure_ne_top _ _)

@[fun_prop] theorem cont_shortWord (L : ℕ) : Continuous (R.shortWord L) := by
  unfold shortWord
  fun_prop

theorem shortWords_pi (L : ℕ) :
    R.shortWords L = Measure.pi (fun _ : Fin L => Measure.pi R.shortfall) := by
  have h := Measure.pi_map_pi (μ := fun i => (R.demand i : Measure ℝ))
    (f := fun i x => R.A i - x) (fun _ => by apply Measurable.aemeasurable; fun_prop)
  exact (Measure.pi_map_pi (μ := fun _ : Fin L => R.day)
    (f := fun _ D i => R.A i - D i) (fun _ => by apply Measurable.aemeasurable; fun_prop)).trans
    (congrArg Measure.pi (funext fun _ => h))

instance prob_shortWords (L : ℕ) : IsProbabilityMeasure (R.shortWords L) := by
  rw [R.shortWords_pi]
  infer_instance

theorem shortWords_eval (L : ℕ) (j : Fin L) (i : Fin R.n) :
    MeasurePreserving (fun x : Fin L → R.Vec => x j i) (R.shortWords L) (R.shortfall i) := by
  rw [R.shortWords_pi]
  exact (measurePreserving_eval _ i).comp (measurePreserving_eval _ j)

theorem shortWords_pos (L : ℕ) : ∀ᵐ x ∂R.shortWords L, ∀ j i, 0 < x j i :=
  ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
    (R.shortWords_eval L j i).quasiMeasurePreserving.ae (R.positive_shortfall i)

theorem shortWords_independent (L : ℕ) :
    iIndepFun (fun a : Fin L × Fin R.n => fun x : Fin L → R.Vec => x a.1 a.2)
      (R.shortWords L) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map ?_).mpr ?_
  · exact fun a => (R.shortWords_eval L a.1 a.2).measurable.aemeasurable
  simp_rw [fun j i => (R.shortWords_eval L j i).map_eq]
  rw [R.shortWords_pi]
  exact (uncurry_preserves (fun _ => R.shortfall)).map_eq

@[fun_prop] theorem cont_slack (L : ℕ) : Continuous (R.slack L) := by
  unfold slack
  fun_prop

theorem X_short (L : ℕ) (w : Fin L → R.Vec) : R.X L (R.shortWord L w) = R.T L w := by
  simp only [X, shortWord, Finset.sum_sub_distrib, T, total]

theorem slack_short (L : ℕ) (w : Fin L → R.Vec) :
    R.slack L (R.shortWord L w) = R.Z L w := by rw [slack, R.X_short, R.Z_eq]

theorem integrable_slack (L : ℕ) : Integrable (R.slack L) (R.shortWords L) := by
  rw [shortWords, integrable_map_measure (R.cont_slack L).aestronglyMeasurable
    (R.cont_shortWord L).aemeasurable]
  simpa only [Function.comp_def,R.slack_short] using R.integrable_Z L

theorem EZ_slack (L : ℕ) : R.EZ L = ∫ x, R.slack L x ∂R.shortWords L := by
  rw [shortWords, integral_map (R.cont_shortWord L).aemeasurable
    (R.cont_slack L).aestronglyMeasurable]
  simp only [R.slack_short, EZ]

theorem rare_X (L : ℕ) (r : ℝ) : R.rare L r = (R.shortWords L).real {x | R.X L x ≤ r} := by
  rw [shortWords, measureReal_def, Measure.map_apply (R.cont_shortWord L).measurable
    (measurableSet_le (R.cont_X L).measurable measurable_const)]
  simp only [preimage_ofPred_eq, R.X_short, rare, measureReal_def]

end OWMR.Retail
