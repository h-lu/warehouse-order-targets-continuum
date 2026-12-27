module

public import Solution.Average

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem split_charges {X I : Type} [MeasurableSpace X] [Fintype I] {μ : Measure X}
    (f : ℕ → X → ℝ) (g : ℕ → I → X → ℝ)
    (hf : ∀ t, Measurable (f t)) (hg : ∀ t i, Measurable (g t i))
    (hp : ∀ᵐ x ∂μ, ∀ t, 0 ≤ f t x) (hq : ∀ t i x, 0 ≤ g t i x) (T : ℕ) :
    (∫⁻ x, ∑ t ∈ Finset.range T, ENNReal.ofReal (f t x + ∑ i, g t i x) ∂μ) =
      (∑ t ∈ Finset.range T, ∫⁻ x, ENNReal.ofReal (f t x) ∂μ) +
      ∑ i, ∑ t ∈ Finset.range T, ∫⁻ x, ENNReal.ofReal (g t i x) ∂μ := by
  rw [lintegral_finsetSum _ (fun t _ => by fun_prop),
    Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← lintegral_finsetSum _ (fun i _ => (hg t i).ennreal_ofReal),
    ← lintegral_add_left (hf t).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hp] with x hx
  rw [ENNReal.ofReal_add (hx t) (Finset.sum_nonneg fun i _ => hq t i x),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hq t i x)]

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ} {ξ : R.Stock L} {π : R.Policy L z}

theorem charge_nonneg (hh : h ∈ R.rates) {s : R.Stock L} {a : R.Flow}
    (ha : R.Feasible s a) (D : R.Vec) : 0 ≤ R.charge h s a D :=
  add_nonneg (mul_nonneg hh.1.le ha.2.2) (Finset.sum_nonneg fun _ _ => R.loss_nonneg _ _)

theorem shifted_nonneg (hh : h ∈ R.rates) {s : R.Stock L} {a : R.Flow}
    (ha : R.Feasible s a) : 0 ≤ R.shifted h s a :=
  add_nonneg (mul_nonneg hh.1.le ha.2.2) (Finset.sum_nonneg fun _ _ => R.Gi_nonneg _ _)

theorem stream_integrable {f : (ℕ → R.Vec) → ℝ} (hf : Continuous f) :
    Integrable f R.stream :=
  integrable_compact_ae (isCompact_pi_infinite (s := fun _ : ℕ => R.box)
    (fun _ => isCompact_Icc)) R.stream_ae hf.continuousOn

def paid (ξ : R.Stock L) (π : R.Policy L z) (i : Fin R.n) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (R.loss i ((R.run ξ π ω t).1.2.1 i - ω.2 t i)) ∂R.experiment z

def forecast (ξ : R.Stock L) (π : R.Policy L z) (i : Fin R.n) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (R.Gi i (R.y (R.run ξ π ω t).1 (R.run ξ π ω t).2 i)) ∂R.experiment z

def rent (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (h * R.W (R.run ξ π ω t).1 (R.run ξ π ω t).2) ∂R.experiment z

theorem paid_lag (ξ : R.Stock L) (π : R.Policy L z) (i : Fin R.n) (t : ℕ) :
    R.paid ξ π i (t + (R.lead i:ℕ)) = R.forecast ξ π i t := by
  simpa only [Measure.restrict_univ] using!
    R.conditional_shift_proof L ξ z π t i univ MeasurableSet.univ

theorem split_N (hh : h ∈ R.rates) (hπ : R.Admissible univ ξ π) (T : ℕ) :
    R.N h ξ π T = (∑ t ∈ Finset.range T, R.rent h ξ π t) +
      ∑ i, ∑ t ∈ Finset.range T, R.paid ξ π i t :=
  split_charges (fun t ω => h * R.W (R.run ξ π ω t).1 (R.run ξ π ω t).2)
    (fun t i ω => R.loss i ((R.run ξ π ω t).1.2.1 i - ω.2 t i))
    (fun t => measurable_const.mul (R.cont_W.measurable.comp (R.measurable_run ξ π t)))
    (fun _ _ => by fun_prop)
    (hπ.mono fun _ hx t => mul_nonneg hh.1.le (hx t).1.2.2) (fun _ i _ => R.loss_nonneg i _) T

theorem split_M (hh : h ∈ R.rates) (hπ : R.Admissible univ ξ π) (T : ℕ) :
    R.M h ξ π T = (∑ t ∈ Finset.range T, R.rent h ξ π t) +
      ∑ i, ∑ t ∈ Finset.range T, R.forecast ξ π i t :=
  split_charges (fun t ω => h * R.W (R.run ξ π ω t).1 (R.run ξ π ω t).2)
    (fun t i ω => R.Gi i (R.y (R.run ξ π ω t).1 (R.run ξ π ω t).2 i))
    (fun t => measurable_const.mul (R.cont_W.measurable.comp (R.measurable_run ξ π t)))
    (fun t i => (R.cont_Gi i).measurable.comp ((measurable_pi_apply i).comp
      (R.cont_y.measurable.comp (R.measurable_run ξ π t))))
    (hπ.mono fun _ hx t => mul_nonneg hh.1.le (hx t).1.2.2) (fun _ i _ => R.Gi_nonneg i _) T

end OWMR.Retail
