module

public import Solution.RunCompare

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
variable (H : R.RunLaw ν F)
include H

theorem stationary_cost (hs : R.Stationary μ (ν.map F)) (h : ℝ) (N : ℕ) :
    R.bundle ν h (fun ω t => (F ω t).1) N = (N:ℝ≥0∞) * R.lawCost h μ := by
  rw [← H.process_eq]
  simp [processCost,hs.2.1]

theorem stationary_sum (hs : R.Stationary μ (ν.map F)) (hh : h ∈ R.rates)
    (hμ : R.FiniteLaw μ) (N : ℕ) :
    Integrable (fun ω => R.pathSum h (F ω) N) ν ∧
    (∫ ω, R.pathSum h (F ω) N ∂ν) = (N:ℝ) * (R.lawCost h μ).toReal := by
  have hi : Integrable (fun ω => R.pathSum h (F ω) N) ν := by
    refine integrable_finsetSum _ fun t _ => ?_
    have hm := H.pair t
    rw [hs.2.1] at hm
    have hj := R.law_integrable hh hμ
    exact (hm.integrable_comp hj.aestronglyMeasurable).mpr hj
  refine ⟨hi,?_⟩
  have he := congrArg ENNReal.toReal ((H.real_bundle hh hi).symm.trans (H.stationary_cost hs h N))
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae (H.sum_nonneg hh _)),
    ENNReal.toReal_mul,ENNReal.toReal_natCast] at he

variable [IsProbabilityMeasure ν] (P : R.Prepared h C)
include P

theorem stationary_opt (hs : R.Stationary μ (ν.map F))
    (ha : ∀ᵐ ω ∂ν, ∀ t, (F ω t).1.2 = C.f (F ω t).1.1)
    (hb : ∀ᵐ ω ∂ν, ‖(F ω 0).1.1‖ ≤ B) :
    R.lawCost h μ = ENNReal.ofReal C.c := by
  have ha' := (H.optimal P ha).average P.rate P.eqn hb
  simp_rw [H.stationary_cost hs] at ha'
  exact tendsto_nhds_unique (constant_total _) ha'

theorem compare (hi : Integrable (fun ω => R.pathSum h (F ω) N) ν)
    (hi₀ : Integrable (fun ω => C.V (F ω 0).1.1) ν)
    (hi₁ : Integrable (fun ω => C.V (F ω N).1.1) ν) :
    (N:ℝ)*C.c + (∫ ω, C.V (F ω 0).1.1 ∂ν) ≤
      (∫ ω, R.pathSum h (F ω) N ∂ν) + ∫ ω, C.V (F ω N).1.1 ∂ν := by
  have hv (j : ℕ) := H.path.mono fun _ hw => P.eqn.test.nonneg _ (hw j).2.1
  have h₀ := integral_nonneg_of_ae (hv 0)
  have h₁ := integral_nonneg_of_ae (hv N)
  have h₂ := integral_nonneg_of_ae (H.sum_nonneg P.rate N)
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg h₂ h₁)).mp
  rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) P.eqn.2.1) h₀,
    ENNReal.ofReal_add h₂ h₁,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ofReal_integral_eq_lintegral_ofReal hi₀ (hv 0),ofReal_integral_eq_lintegral_ofReal hi₁ (hv N),
    ← H.real_bundle P.rate hi]
  exact H.telescope_le P N

theorem equal (ha : ∀ᵐ ω ∂ν, ∀ t, (F ω t).1.2 = C.f (F ω t).1.1)
    (hb : ∀ᵐ ω ∂ν, ∀ t, ‖(F ω t).1.1‖ ≤ B) (N : ℕ) :
    (N:ℝ)*C.c + (∫ ω, C.V (F ω 0).1.1 ∂ν) =
      (∫ ω, R.pathSum h (F ω) N ∂ν) + ∫ ω, C.V (F ω N).1.1 ∂ν := by
  have hv (j : ℕ) := H.path.mono fun _ hw => P.eqn.test.nonneg _ (hw j).2.1
  have hi (j : ℕ) := H.value_int P (hb.mono fun _ hw => hw j)
  have h₀ := integral_nonneg_of_ae (hv 0)
  have h₁ := integral_nonneg_of_ae (hv N)
  have h₂ := integral_nonneg_of_ae (H.sum_nonneg P.rate N)
  have h₃ : 0 ≤ (N:ℝ)*C.c := mul_nonneg (Nat.cast_nonneg _) P.eqn.2.1
  apply (ENNReal.ofReal_eq_ofReal_iff (add_nonneg h₃ h₀) (add_nonneg h₂ h₁)).mp
  rw [ENNReal.ofReal_add h₃ h₀,ENNReal.ofReal_add h₂ h₁,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,ofReal_integral_eq_lintegral_ofReal (hi 0) (hv 0),
    ofReal_integral_eq_lintegral_ofReal (hi N) (hv N),
    ← H.real_bundle P.rate (H.path_int P N hb)]
  exact ((H.optimal P ha).telescope P.rate P.eqn.2.1 P.eqn.test N).symm

end RunLaw
end OWMR.Retail
