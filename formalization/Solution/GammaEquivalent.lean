module

public import Solution.LogProduct

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Asymptotics
variable (R : Retail) {c p β : R.Vec} {δ : ℝ} {q : Fin R.n → ℝ → ℝ}

theorem weighted_rows (hc : R.Powers c p) (β : R.Vec) :
    R.Concentrates (R.normalized c p) (fun L x => ∑ i, β i * R.row i L x)
      (R.logLimit p β) := by
  have he : R.logLimit p β = ∑ i, β i * (R.d * p i / (∑ k, p k)) := by
    rw [logLimit, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  exact concentrates_sum (u := fun i L x => β i * R.row i L x)
    (fun i => (R.row_concentrates hc i).map
      (u := fun y => β i * y) (by fun_prop)) _

theorem product_limit (h : R.Ratios c p β δ q) :
    R.Concentrates (R.normalized c p) (R.productRatio δ q) (Real.exp (R.logLimit p β)) := by
  have ht := (R.log_concentrates h).add (R.weighted_rows h.1 β)
  simp only [sub_add_cancel,zero_add] at ht
  refine (ht.map (u := Real.exp) Real.continuous_exp.continuousAt).congr_good
    (R.smallBox_limit h.1 δ h.2.1.1) ?_
  exact fun _ _ hx => Real.exp_log (R.product_pos h hx)

theorem ratio_limit_proof : R.ratioLimitGoal := by
  intro c p β δ q h C hC hu
  have (L : ℕ) := R.normalized_prob h.1 L
  have hb := R.product_bound h hC hu
  exact ⟨fun L _ => hb L, R.log_concentrates h, R.product_limit h,
    (R.product_limit h).mean (R.ratio_integrable h) (Eventually.of_forall hb)⟩

theorem gamma_equivalent_proof : R.gammaEquivalentGoal := by
  intro c p β h
  obtain ⟨δ,q,hq,⟨C,hC,hu⟩,_⟩ := R.ratio_proof c p β h
  have ht := (R.ratio_limit_proof c p β δ q hq C hC hu).2.2.2
  let v := Real.exp (R.logLimit p β)
  have hv : 0 < v := Real.exp_pos _
  let f := fun L => ∫ x, R.productRatio δ q L x ∂R.normalized c p L
  have he : IsEquivalent atTop f (fun _ => v) := by
    rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ => hv.ne')]
    have hu' : Tendsto f atTop (𝓝 v) := ht
    simpa only [div_self hv.ne'] using! hu'.div_const v
  refine ⟨fun L _ => mul_pos (R.scale_pos hq.1 L) hv,
    (IsEquivalent.refl.sub_isLittleO (R.outside_little hq.2.1)).symm.trans ?_⟩
  refine ((IsEquivalent.refl (u := R.simplexScale c p)).mul he).congr_left
    (Eventually.of_forall fun L => ?_)
  simp only [Pi.mul_apply,Pi.sub_apply, R.ratio_integral hq L, f, add_sub_cancel_left]

end OWMR.Retail
