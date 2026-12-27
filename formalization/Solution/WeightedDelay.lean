module

public import Solution.Reset

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem weighted_shift {f g : ℕ → ℝ} {K β : ℝ} {d l : ℕ} (hβ : β ∈ Icc 0 1)
    (hdl : l ≤ d) (hp : ∑ t ∈ Finset.range d, ENNReal.ofReal (g t) ≤ ENNReal.ofReal K)
    (he : ∀ t, g (d+t) = f (l+t)) :
    ∑' t, ENNReal.ofReal (β^t * g t) ≤
      (∑' t, ENNReal.ofReal (β^t * f t)) + ENNReal.ofReal K := by
  rw [ENNReal.tsum_eq_iSup_nat,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  refine (Finset.sum_le_sum_of_subset
    (f := fun t => ENNReal.ofReal (β^t * g t)) (Finset.range_mono (Nat.le_add_left n d))).trans ?_
  rw [Finset.sum_range_add,add_comm]
  refine add_le_add (le_trans ?_ (le_iSup _ (l+n))) (le_trans ?_ hp)
  · rw [Finset.sum_range_add]
    refine le_add_left (Finset.sum_le_sum fun t _ => ?_)
    rw [he,ENNReal.ofReal_mul (pow_nonneg hβ.1 _),ENNReal.ofReal_mul (pow_nonneg hβ.1 _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one hβ.1 hβ.2 (Nat.add_le_add_right hdl t))) _
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_mul (pow_nonneg hβ.1 _)]
    exact mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr
      (pow_le_one₀ hβ.1 hβ.2))

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {x y : ℕ → R.Pair L}
  {T : ℕ} {h β B : ℝ}

theorem Shadows.discount_bound (hs : R.Shadows D T x y) (hh : h ∈ R.rates)
    (hβ : β ∈ Ico 0 1) (hy : R.Reduced (y 0).1) (hb : ‖(y 0).1‖ ≤ B) :
    ∑' t, ENNReal.ofReal (β^t * R.cost h (y t).1 (y t).2) ≤
      (∑' t, ENNReal.ofReal (β^t * R.cost h (x t).1 (x t).2)) +
      ENNReal.ofReal (((T:ℝ)+(L:ℕ)) * (R.costCeiling B +
        R.waitSlope R.Hmin * ((T:ℝ)+(L:ℕ)))) := by
  refine weighted_shift (d := T+(L:ℕ)) (l := L) ⟨hβ.1,hβ.2.le⟩ (Nat.le_add_left _ _) ?_ ?_
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => R.cost_nonneg hh (hs.constraints j).2.1)]
    apply ENNReal.ofReal_le_ofReal
    have hc := R.allocation_ceiling hh hy.2 (fun i => (le_abs_self _).trans
      ((norm_le_pi_norm (y 0).1.1 i).trans ((norm_fst_le _).trans hb)))
      ((R.back_norm (y 0).1).trans ((norm_snd_le _).trans hb))
    have hle (t) (ht : t < T+(L:ℕ)) :
        R.cost h (y t).1 (y t).2 ≤ R.costCeiling B + R.waitSlope R.Hmin * ((T:ℝ)+(L:ℕ)) := by
      rw [cost,hs.held t ht]
      exact (R.wait_cost hh hs.box _ (hs.before ht) t).trans (add_le_add hc
        (mul_le_mul (R.wait_uniform hh) (by exact_mod_cast ht.le) (Nat.cast_nonneg _)
          (R.waitSlope_nonneg R.Hmin_rate)))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add] using
      Finset.sum_le_sum (s := Finset.range (T+(L:ℕ))) (fun t ht => hle t (Finset.mem_range.mp ht))
  · intro t
    have ht := Nat.le_add_right (L:ℕ) t
    rw [Nat.add_assoc,cost,cost,hs.receipt ht,hs.copied _ ht]

theorem Shadows.reduced (hs : R.Shadows D T x y) (hy : R.Reduced (y 0).1)
    (hx : ∀ j, R.Allowed (x j).1 (x j).2) (j : ℕ) :
    R.Reduced (y j).1 ∧ R.Allowed (y j).1 (y j).2 := by
  have hn (k) : 0 ≤ (y k).2.1 := by
    rcases lt_or_ge k (T+(L:ℕ)) with hk | hk
    · rw [hs.held k hk]
      exact add_nonneg hy.2 (R.cum_nonneg hs.box _)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ k by omega)
    rw [hs.copied _ (by omega)]
    exact (hx _).2
  refine ⟨?_,(hs.constraints j).2,hn j⟩
  cases j with
  | zero => exact hy
  | succ j =>
    refine ⟨(hs.constraints _).1,?_⟩
    rw [hs.stepY]
    exact add_nonneg (hn j) (hs.box j).1

end OWMR.Retail
