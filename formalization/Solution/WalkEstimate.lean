module

public import Solution.JointWalk

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


variable {R : Retail} {L : ℕ+} {h κ c : ℝ} {C : R.Control L} {x y : R.State L}

def WalkEstimate (R : Retail) {L : ℕ+} (C : R.Control L) (κ c : ℝ) : Prop :=
  ∀ x ∈ C.bandSet, ∀ y ∈ C.bandSet, ∀ t : ℕ,
    c * (∫ D, R.discrepancy κ (C.jointWalk x y D) t ∂R.stream) ≤
      (C.V x + C.V y)/2 - C.V ((1/2:ℝ) • (x+y))

theorem Ready.estimate (H : R.Ready h C) (hd : R.ClosedDensities) (hk : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ R.WalkEstimate C κ c := by
  obtain ⟨c,_,hc,_,_,he,_⟩ := R.midpoint_proof hd L h C H κ hk
  refine ⟨c,hc,fun x hx y hy t => ?_⟩
  have hm := (H.joint_meas x y).aemeasurable (μ := R.stream)
  have hi : ∀ᵐ u ∂R.stream.map (C.jointWalk x y), (u 0).1.1.1 = x ∧ (u 0).1.2.1 = y :=
    (ae_map_iff hm ((measurableSet_eq_fun (measurable_pi_apply 0).fst.fst.fst
      measurable_const).inter (measurableSet_eq_fun (measurable_pi_apply 0).fst.snd.fst
      measurable_const))).mpr (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
  obtain ⟨hf,hg⟩ := H.joint_band hx hy
  have hu := he _ (H.joint_coupled hx hy) hf hg x y hi t
  rwa [integral_map hm (R.measurable_discrepancy κ t).aestronglyMeasurable] at hu

theorem Ready.disc_int (H : R.Ready h C) (κ : ℝ) (x y : R.State L) (t : ℕ) :
    Integrable (fun D => R.discrepancy κ (C.jointWalk x y D) t) R.stream :=
  (R.discrepancy_integrable κ t).comp_measurable (H.joint_meas x y)

def Control.span (C : R.Control L) : ℝ := max 1 (C.pbar + R.LA L)

theorem Control.span_pos (C : R.Control L) : 0 < C.span := zero_lt_one.trans_le (le_max_left _ _)

theorem Control.untruncate (C : R.Control L) {p q : ℝ} (hp : p ∈ Icc (-R.LA L) C.pbar)
    (hq : q ∈ Icc (-R.LA L) C.pbar) : |p-q| ^ 2 ≤ C.span^2 * trunc (p-q)^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rcases le_total |p-q| 1 with h|h
  · rw [trunc_small h]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
  rw [trunc,min_eq_left h,mul_one]
  exact (abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩ :
    |p-q| ≤ C.pbar + R.LA L).trans (le_max_right _ _)

end OWMR.Retail
