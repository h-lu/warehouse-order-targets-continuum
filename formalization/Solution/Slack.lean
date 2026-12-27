module

public import Solution.LawIntegrals
public import Solution.Lead
public import Solution.CommonGain

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β m : ℝ} {V : R.State L → ℝ}
  {μ : Measure (R.Pair L)}

theorem fst_law_integral (hi : Integrable V μ.fst) :
    Integrable (fun q => V q.1) μ ∧ (∫ q, V q.1 ∂μ) = ∫ s, V s ∂μ.fst :=
  ⟨hi.comp_measurable measurable_fst,
    (integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable).symm⟩

theorem dp_loss_integral (hh : h ∈ R.rates) (hu : R.FiniteLaw μ)
    (hi : Integrable V μ.fst) (β : ℝ) :
    Integrable (fun q => R.dp h β V q.1 q.2 - V q.1) μ ∧
    (∫ q, R.dp h β V q.1 q.2 - V q.1 ∂μ) =
      (R.lawCost h μ).toReal - (1-β) * ∫ s, V s ∂μ.fst := by
  obtain ⟨hn,hen⟩ := R.invariant_integral hu.1 hi
  obtain ⟨hs,hes⟩ := R.fst_law_integral hi
  have hc := R.law_integrable hh hu
  have hj : Integrable (fun q => R.dp h β V q.1 q.2) μ := hc.add (hn.const_mul β)
  refine ⟨hj.sub hs,?_⟩
  rw [integral_sub hj hs,hes,R.law_toReal hh hu]
  unfold dp
  rw [integral_add hc (hn.const_mul β),integral_const_mul,hen]
  ring

theorem slack_proof : R.slackGoal := by
  intro L h hh μ hu
  have := hu.1.1
  refine ⟨R.law_finite hh hu,?_⟩
  intro β hb m V H
  have hi := R.law_discount hh hu (β := β) ⟨by linarith [hb.1],hb.2⟩ H
  obtain ⟨hj,he⟩ := R.dp_loss_integral hh hu hi β
  refine ⟨hi,hj,hu.1.2.1.mono (fun q hq => sub_nonneg.mpr (H.le hq.1 hq.2)),he,he.le.trans ?_⟩
  have hl := le_mean (R.fst_law_integral hi).1 (hu.1.2.1.mono fun _ hq => H.lower hq.1)
  rw [(R.fst_law_integral hi).2] at hl
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb.2.le)) _

end OWMR.Retail
