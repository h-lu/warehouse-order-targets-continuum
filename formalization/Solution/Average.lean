module

public import Solution.Conditional
public import Obligations.Balance

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem constant_per_date {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun t : ℕ => c / t) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div (tendsto_const_nhds (x := c))
    (Or.inr ENNReal.top_ne_zero) ENNReal.tendsto_nat_nhds_top (Or.inr hc)
  rwa [ENNReal.div_top] at h

theorem shift_factor (k : ℕ) :
    Tendsto (fun t : ℕ => ((t+k:ℕ) : ℝ≥0∞) / t) atTop (𝓝 1) := by
  have h := (constant_per_date (ENNReal.natCast_ne_top k)).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Nat.cast_add, ENNReal.add_div, ENNReal.div_self (by exact_mod_cast ht.ne')
    (ENNReal.natCast_ne_top _)]

theorem shift_bound {M N : ℕ → ℝ≥0∞} {k : ℕ} {c : ℝ≥0∞}
    (h : ∀ᶠ t in atTop, M t ≤ N (t+k) + c) :
    ∀ᶠ t in atTop, M t / t ≤ (N (t+k) / (t+k:ℕ)) * ((t+k:ℕ) / (t:ℝ≥0∞)) + c/t := by
  filter_upwards [eventually_gt_atTop 0,h] with t ht hh
  refine (ENNReal.div_le_div_right hh _).trans ?_
  rw [ENNReal.add_div]
  have hx : ((t+k:ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show t+k ≠ 0 by omega)
  rw [div_eq_mul_inv ((t+k:ℕ) : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel hx
    (ENNReal.natCast_ne_top _), div_eq_mul_inv (N _)]

theorem shift_averages {M N : ℕ → ℝ≥0∞} {k : ℕ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ᶠ t in atTop, M t ≤ N (t+k) + c) :
    upperAverage M ≤ upperAverage N ∧ lowerAverage M ≤ lowerAverage N := by
  let f := fun t : ℕ => N (t+k) / (t+k:ℕ)
  let g := fun t : ℕ => M t / t
  let a := fun t : ℕ => ((t+k:ℕ) : ℝ≥0∞) / t
  have ha : Tendsto a atTop (𝓝 1) := shift_factor k
  have hb := constant_per_date hc
  have hu : ∀ᶠ t in atTop, g t ≤ f t * a t + c/t := shift_bound h
  constructor
  · unfold upperAverage
    rw [← limsup_nat_add (fun t => N t / t) k]
    change limsup g atTop ≤ limsup f atTop
    by_contra! hn
    obtain ⟨b,hb1,hb2⟩ := exists_between hn
    have ht := (ENNReal.Tendsto.mul (tendsto_const_nhds (x := b))
      (Or.inr ENNReal.one_ne_top) ha (Or.inl one_ne_zero)).add hb
    rw [mul_one,add_zero] at ht
    apply hb2.not_ge
    rw [← ht.limsup_eq]
    exact limsup_le_limsup ((hu.and (eventually_lt_of_limsup_lt hb1)).mono
      fun t h => h.1.trans (add_le_add_left (mul_le_mul_left h.2.le _) _))
  · unfold lowerAverage
    rw [← liminf_nat_add (fun t => N t / t) k]
    change liminf g atTop ≤ liminf f atTop
    obtain ⟨φ,hφ,hp⟩ := exists_seq_tendsto_liminf (f := atTop) (u := f)
    have ht := (ENNReal.Tendsto.mul hφ (Or.inr ENNReal.one_ne_top)
      (ha.comp hp) (Or.inl one_ne_zero)).add (hb.comp hp)
    rw [mul_one,add_zero] at ht
    refine le_trans (liminf_le_liminf_of_le hp (u := g)) ?_
    rw [← liminf_comp]
    refine le_trans ?_ ht.liminf_eq.le
    exact liminf_le_liminf (hp.eventually hu)

end OWMR.Retail
