module

public import Solution.Simulation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


/-- Conditional expectation tested on any event of the first observation.
No finite mean is required of the joint charge. -/
theorem fresh_test {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [SFinite ν]
    {f : X → Y} {g : X → Z}
    (h : MeasurePreserving (fun x => (f x,g x)) μ ((μ.map f).prod ν))
    {B : Set Y} (hB : MeasurableSet B) (F : Y → Z → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x in f ⁻¹' B, F (f x) (g x) ∂μ) =
      ∫⁻ x in f ⁻¹' B, ∫⁻ z, F (f x) z ∂ν ∂μ := by
  have he := setLIntegral_map (μ := μ) (hB.prod MeasurableSet.univ) hF h.measurable
  have hp : (fun x => (f x,g x)) ⁻¹' (B ×ˢ univ) = f ⁻¹' B := by ext x; simp
  rw [h.map_eq,hp,← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ hF.aemeasurable] at he
  exact he.symm.trans (setLIntegral_map hB hF.lintegral_prod_right h.measurable.fst)

variable (R : Retail) {L : ℕ+} {z : Seed}

theorem shift_test {Y : Type} [MeasurableSpace Y] {t : ℕ}
    {f : z.Ω × (ℕ → R.Vec) → Y} (hf : Measurable[R.info z t] f) (m : ℕ)
    {B : Set (z.Ω × (ℕ → R.Vec))} (hB : MeasurableSet[R.info z t] B)
    (F : Y → (Fin m → R.Vec) → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ ω in B, F (f ω) (fun j => ω.2 (t+j.val)) ∂R.experiment z) =
      ∫⁻ ω in B, ∫⁻ w, F (f ω) w ∂R.words m ∂R.experiment z := by
  obtain ⟨s, hs, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hm := (R.prior_adapted z t).prodMk hf
  exact fresh_test (R.adapted_window hm m) (hs.preimage measurable_fst)
    (fun y w => F y.2 w) (hF.comp (measurable_fst.snd.prodMk measurable_snd))

theorem expected_loss (i : Fin R.n) (y : ℝ) :
    (∫⁻ w, ENNReal.ofReal (R.loss i (y - ∑ j, w j i)) ∂R.words ((R.lead i:ℕ)+1)) =
      ENNReal.ofReal (R.Gi i y) := by
  rw [Gi,ofReal_integral_eq_lintegral_ofReal (R.integrable_loss i y)
    (Eventually.of_forall fun _ => R.loss_nonneg i _), retailLaw,
    lintegral_map (by fun_prop) (by fun_prop)]

theorem conditional_shift_proof : R.conditionalShiftGoal := by
  intro L ξ z π t i B hB
  let f := fun ω => R.y (R.run ξ π ω t).1 (R.run ξ π ω t).2 i
  have hf : Measurable[R.info z t] f :=
    (measurable_pi_apply i).comp (R.cont_y.measurable.comp (R.run_adapted ξ π t))
  have h := R.shift_test hf ((R.lead i:ℕ)+1) hB
    (fun y w => ENNReal.ofReal (R.loss i (y - ∑ j, w j i))) (by
      unfold Function.uncurry
      fun_prop)
  simp_rw [R.expected_loss] at h
  refine Eq.trans (lintegral_congr fun ω => ?_) h
  dsimp only [f]
  rw [R.net_at_receipt, ← Fin.sum_univ_eq_sum_range]

end OWMR.Retail
