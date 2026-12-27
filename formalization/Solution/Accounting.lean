module

public import Solution.Graph

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

/-- Split costs before integration. Only the two differences must be nonnegative.
The formula still holds if one of the four expectations is infinite. -/
theorem expectation_account {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {c : ℝ} {f m p : X → ℝ} (hc : 0 ≤ c)
    (hm : Measurable m) (hf : ∀ᵐ u ∂μ, 0 ≤ m u ∧ m u ≤ f u ∧ c ≤ p u)
    (he : (∫⁻ u, ENNReal.ofReal (m u) ∂μ) = ∫⁻ u, ENNReal.ofReal (p u) ∂μ)
    (hmf : Measurable f) :
    (∫⁻ u, ENNReal.ofReal (f u) ∂μ) =
      ENNReal.ofReal c + ∫⁻ u, ENNReal.ofReal (f u - m u + (p u - c)) ∂μ := by
  have h₁ : (fun u => ENNReal.ofReal (f u)) =ᵐ[μ]
      fun u => ENNReal.ofReal (m u) + ENNReal.ofReal (f u - m u) := by
    filter_upwards [hf] with u hu
    rw [← ENNReal.ofReal_add hu.1 (sub_nonneg.mpr hu.2.1),add_sub_cancel]
  have h₂ : (fun u => ENNReal.ofReal (p u)) =ᵐ[μ]
      fun u => ENNReal.ofReal c + ENNReal.ofReal (p u - c) := by
    filter_upwards [hf] with u hu
    rw [← ENNReal.ofReal_add hc (sub_nonneg.mpr hu.2.2),add_sub_cancel]
  have h₃ : (fun u => ENNReal.ofReal (f u - m u + (p u - c))) =ᵐ[μ]
      fun u => ENNReal.ofReal (f u - m u) + ENNReal.ofReal (p u - c) := by
    filter_upwards [hf] with u hu
    exact ENNReal.ofReal_add (sub_nonneg.mpr hu.2.1) (sub_nonneg.mpr hu.2.2)
  rw [lintegral_congr_ae h₁,lintegral_add_left hm.ennreal_ofReal,he,
    lintegral_congr_ae h₂,lintegral_add_left measurable_const,lintegral_const,
    measure_univ,mul_one,lintegral_congr_ae h₃,lintegral_add_left (f := fun u => ENNReal.ofReal (f u - m u))
      (hmf.sub hm).ennreal_ofReal,
    add_assoc,add_comm (∫⁻ u, ENNReal.ofReal (p u - c) ∂μ)]

variable (R : Retail) {L : ℕ+} {h a : ℝ} {Q : Measure (R.Process L)}

theorem regret_nonneg (hh : h ∈ R.rates) {l : ℕ} (ha : R.BestReceipt l h a)
    (p : ℝ) {b : ℝ} {v : R.Vec} (hv : b ≤ ∑ i, v i) :
    0 ≤ R.regret l h a p b v :=
  add_nonneg (sub_nonneg.mpr (R.m_le hh hv)) (sub_nonneg.mpr (ha p).1)

theorem expected_receipt (hh : h ∈ R.rates) (l : ℕ) (p : ℝ) :
    (∫⁻ w, ENNReal.ofReal (R.m h (p + R.X l w)) ∂R.words l) = ENNReal.ofReal (R.receipt l h p) :=
  (ofReal_integral_eq_lintegral_ofReal (R.integrable_m_X hh l p)
    (Eventually.of_forall fun _ => R.m_nonneg hh _)).symm

theorem free_front (hQ : R.FreeLaw Q) (t : ℕ) :
    ∀ᵐ u ∂Q, R.front (u (t+(L:ℕ))).1.1 = (u t).1.2.2 + R.X L (R.window L t u) :=
  hQ.2.mono fun u hu =>
    R.front_shift (u := fun t => (u t).1) (D := fun t => (u t).2) (fun k => (hu k).2.2) t

theorem receipt_test (hh : h ∈ R.rates) (hQ : R.FreeLaw Q) (t : ℕ)
    (B : Set ((Fin t → R.Pair L × R.Vec) × R.Pair L)) (hB : MeasurableSet B) :
    (∫⁻ u in R.seen t ⁻¹' B, ENNReal.ofReal (R.m h (R.front (u (t+(L:ℕ))).1.1)) ∂Q) =
      ∫⁻ u in R.seen t ⁻¹' B, ENNReal.ofReal (R.receipt L h (u t).1.2.2) ∂Q := by
  have := hQ.1.1
  have he := fresh_test (R.fresh_window hQ.1 L t) hB
    (fun y w => ENNReal.ofReal (R.m h (y.2.2.2 + R.X L w))) (by
      exact ((R.cont_m hh).measurable.comp
        (measurable_fst.snd.snd.snd.add ((R.cont_X _).measurable.comp measurable_snd))).ennreal_ofReal)
  simp_rw [R.expected_receipt hh] at he
  refine Eq.trans (lintegral_congr_ae ?_) he
  filter_upwards [ae_restrict_of_ae (R.free_front hQ t)] with u hu
  rw [hu]; rfl

theorem receipt_expectation (hh : h ∈ R.rates) (hQ : R.FreeLaw Q) (t : ℕ) :
    (∫⁻ u, ENNReal.ofReal (R.m h (R.front (u (t+(L:ℕ))).1.1)) ∂Q) =
      ∫⁻ u, ENNReal.ofReal (R.receipt L h (u t).1.2.2) ∂Q := by
  simpa using R.receipt_test hh hQ t univ MeasurableSet.univ

theorem receiptAccounting_proof : R.receiptAccountingGoal := by
  intro L h hh a ha
  refine ⟨fun z s π hπ => R.induced_free hπ,fun Q hQ t => ?_⟩
  have := hQ.1.1
  refine ⟨?_, R.receipt_test hh hQ t, ?_⟩
  · filter_upwards [R.free_front hQ t,hQ.2] with u hu hf
    exact ⟨hu,R.regret_nonneg hh ha _ (hf _).2.1.1⟩
  · dsimp only
    rw [R.marginal_cost]
    exact expectation_account (R.receipt_nonneg hh L a)
      ((R.cont_m hh).measurable.comp (R.cont_front.measurable.comp
        (measurable_pi_apply (t+(L:ℕ))).fst.fst))
      (hQ.2.mono fun u hf => ⟨R.m_nonneg hh _,R.m_le hh (hf _).2.1.1,(ha _).1⟩)
      (R.receipt_expectation hh hQ t)
      ((R.cont_cost h).measurable.comp (measurable_pi_apply (t+(L:ℕ))).fst)

end OWMR.Retail
