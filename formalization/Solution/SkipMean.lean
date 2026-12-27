module

public import Solution.LookBack

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h κ : ℝ} {C : R.Control L} {W : R.WordData C}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {t k j : ℕ} {P : Finset ℝ}
  {μ ν : Measure (R.Pair L)}
  {d c b K : ℝ} {J : ℕ}

theorem Coupled.disc_mean (hq : R.Coupled Q) (κ : ℝ) (t : ℕ) :
    (∫ u, R.discrepancy κ u t ∂Q) ∈ Icc 0 1 := by
  have := hq.1.1
  exact ⟨integral_nonneg (fun _ => (R.discrepancy_mem _ _ _).1),
    mean_le (R.discrepancy_integrable _ _) (Eventually.of_forall fun _ =>
      (R.discrepancy_mem _ _ _).2)⟩

theorem skip_mean (hq : R.Coupled Q)
    (hi : IntegrableOn (fun u : R.Process L => distanceTo P (u t).1.2.2 ^ 2)
      (W.event t) (Q.map R.one)) (hK : 0 < K)
    (hs : ∀ᵐ u ∂Q, R.one u ∈ W.event t → distanceTo P (u t).1.1.2.2 ^ 2 ≤ K *
      ∑ j ∈ Finset.Icc (t-W.k) t, R.discrepancy W.trigger u j) :
    (∫ u in W.event t, distanceTo P (u t).1.2.2 ^ 2 ∂Q.map R.one) ≤
      K * ∑ j ∈ Finset.Icc (t-W.k) t, ∫ u, R.discrepancy W.trigger u j ∂Q := by
  have := hq.1.1
  have hm : MeasurePreserving R.one Q (Q.map R.one) := ⟨R.measurable_one,rfl⟩
  have hp := hm.restrict_preimage (W.event_meas t)
  have hj : Integrable (fun u => ∑ j ∈ Finset.Icc (t-W.k) t, R.discrepancy W.trigger u j) Q :=
    integrable_finsetSum _ fun _ _ => R.discrepancy_integrable _ _
  rw [← pull_mean hp hi,← integral_finsetSum _ (fun j _ => R.discrepancy_integrable W.trigger j),
    ← integral_const_mul]
  have hnn : ∀ᵐ u ∂Q, 0 ≤ K * ∑ j ∈ Finset.Icc (t-W.k) t, R.discrepancy W.trigger u j :=
    Eventually.of_forall fun _ => mul_nonneg hK.le (Finset.sum_nonneg fun _ _ =>
      (R.discrepancy_mem _ _ _).1)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s := R.one ⁻¹' W.event t))
    hnn (hj.const_mul _))
  exact integral_mono_ae ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi)
    (hj.const_mul _).integrableOn ((ae_restrict_iff' ((W.event_meas _).preimage
      R.measurable_one)).mpr hs)

theorem FiniteLaw.excess (hv : R.FiniteLaw ν) (H : R.Ready h C) :
    ∃ D : ℝ, 0 ≤ D ∧ R.lawCost h ν = ENNReal.ofReal (C.c+D) := by
  have hf := R.law_finite H.prep.rate hv
  have hh := ENNReal.toReal_mono hf.ne (H.prep.verified.2.2.2.2.2 _ hv).1
  rw [ENNReal.toReal_ofReal H.prep.eqn.2.1] at hh
  refine ⟨_,sub_nonneg.mpr hh,?_⟩
  rw [add_sub_cancel,ENNReal.ofReal_toReal hf.ne]

end OWMR.Retail
