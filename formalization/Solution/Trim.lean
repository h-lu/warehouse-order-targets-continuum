module

public import Solution.Tight

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem trim_factor {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (k : ℕ) :
    Tendsto (fun j => (H j : ℝ≥0∞) / ((H j - k : ℕ) : ℝ≥0∞)) atTop (𝓝 1) := by
  refine ((shift_factor k).comp ((tendsto_sub_atTop_nat k).comp hH)).congr' ?_
  filter_upwards [hH.eventually (eventually_ge_atTop k)] with j hj
  simp only [Function.comp_apply,Nat.sub_add_cancel hj]

theorem trim_cost {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (k : ℕ)
    (f : ℕ → ℝ≥0∞) :
    ∀ᶠ j in atTop, f j / (H j - k : ℕ) =
      (f j / (H j:ℝ≥0∞)) * ((H j:ℝ≥0∞) / (H j - k : ℕ)) := by
  filter_upwards [hH.eventually (eventually_gt_atTop 0)] with j hj
  rw [div_eq_mul_inv (H j:ℝ≥0∞),← mul_assoc,
    ENNReal.div_mul_cancel (by exact_mod_cast hj.ne') (ENNReal.natCast_ne_top _),div_eq_mul_inv]

theorem trim_bounded {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (k : ℕ)
    {f : ℕ → ℝ≥0∞} {K : ℝ≥0∞} (hb : ∀ᶠ j in atTop, f j / (H j:ℝ≥0∞) ≤ K) :
    ∀ᶠ j in atTop, (H j + f j) / (H j - k : ℕ) ≤ 2 + K * 2 := by
  filter_upwards [hb,(trim_factor hH k).eventually (gt_mem_nhds (by norm_num : (1:ℝ≥0∞) < 2)),
    trim_cost hH k f] with j hj hh he
  rw [ENNReal.add_div,he]
  exact add_le_add hh.le (mul_le_mul' hj hh.le)

theorem trim_liminf {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (k : ℕ)
    {f g : ℕ → ℝ≥0∞} (hg : ∀ᶠ j in atTop, g j ≤ f j / (H j - k : ℕ)) :
    liminf g atTop ≤ liminf (fun j => f j / (H j:ℝ≥0∞)) atTop := by
  obtain ⟨j,hj,hc⟩ := liminf_subsequence (fun j => f j / (H j:ℝ≥0∞))
  have ht := ENNReal.Tendsto.mul hc (Or.inr ENNReal.one_ne_top)
    ((trim_factor hH k).comp hj.tendsto_atTop) (Or.inl one_ne_zero)
  rw [mul_one] at ht
  refine le_trans (liminf_le_liminf_of_le hj.tendsto_atTop (u := g)) ?_
  rw [← liminf_comp]
  refine le_trans ?_ ht.liminf_eq.le
  refine liminf_le_liminf ?_
  filter_upwards [hj.tendsto_atTop.eventually hg,
    hj.tendsto_atTop.eventually (trim_cost hH k f)] with i hi he
  exact hi.trans_eq he

theorem tendsto_trim {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (k : ℕ)
    {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : Tendsto (fun j => f j / (H j:ℝ≥0∞)) atTop (𝓝 c)) :
    Tendsto (fun j => f j / (H j - k : ℕ)) atTop (𝓝 c) := by
  have h := ENNReal.Tendsto.mul hf (Or.inr ENNReal.one_ne_top)
    (trim_factor hH k) (Or.inl one_ne_zero)
  rw [mul_one] at h
  exact h.congr' ((trim_cost hH k f).mono fun _ he => he.symm)

theorem retained_eq (L : ℕ+) (H : ℕ) : retained L H = H - (1 + (L:ℕ)) := Nat.sub_sub _ _ _

theorem tendsto_retained (L : ℕ+) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun i => retained L (H i)) atTop atTop :=
  ((tendsto_sub_atTop_nat (L:ℕ)).comp (tendsto_sub_atTop_nat 1)).comp hH

end OWMR.Retail
