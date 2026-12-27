module

public import Solution.SingleSaving

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem saving_limit {x y : ℕ → ℝ} {a c D : ℝ} {k : ℕ}
    (ha : 0 < a) (hd : 0 ≤ D) (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n)
    (hl : ENNReal.ofReal c ≤ liminf (fun n => ENNReal.ofReal (y n) / ((n+k : ℕ):ℝ≥0∞)) atTop)
    (hu : ∀ n, y n + a * x n ≤ ((n+k : ℕ):ℝ) * (c + D/2)) :
    limsup (fun n => x n / (n:ℝ)) atTop ≤ ((k:ℝ)+1)/(2*a) * D := by
  have hb : IsCoboundedUnder (· ≤ ·) atTop (fun n => x n / (n:ℝ)) :=
    isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall fun n =>
      div_nonneg (hx n) (Nat.cast_nonneg n))
  have he (ε : ℝ) (hp : 0 < ε) :
      ∀ᶠ n in atTop, ((n+k : ℕ):ℝ) * (c-ε) ≤ y n := by
    by_cases hc : c-ε ≤ 0
    · exact Eventually.of_forall fun n =>
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hc).trans (hy n)
    have ht := ((ENNReal.ofReal_lt_ofReal_iff (show 0 < c by linarith)).mpr
      (sub_lt_self c hp)).trans_le hl
    filter_upwards [eventually_lt_of_lt_liminf ht,eventually_gt_atTop (0:ℕ)] with n hn hpos
    have hn' : (0:ℝ) < ((n+k : ℕ):ℝ) := by positivity
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_div_of_pos hn'] at hn
    rw [mul_comm]
    exact (le_div_iff₀ hn').mp ((ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (hy n) hn'.le)).mp hn.le)
  have H (ε : ℝ) (hp : 0 < ε) :
      limsup (fun n => x n / (n:ℝ)) atTop ≤ ((k:ℝ)+1)/(2*a) * (D + 2*ε) := by
    apply limsup_le_of_le hb
    filter_upwards [he ε hp,eventually_ge_atTop (1:ℕ)] with n hne hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hnk : ((n+k : ℕ):ℝ) ≤ (n:ℝ)*((k:ℝ)+1) := by
      rw [Nat.cast_add]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h₁ : 2*a*x n ≤ ((n+k : ℕ):ℝ)*(D + 2*ε) := by linarith [hu n]
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hnk (by positivity))
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith : (0:ℝ) < n) (by positivity)]
    linarith
  have ht : Tendsto (fun ε : ℝ => ((k:ℝ)+1)/(2*a) * (D + 2*ε)) (𝓝[>] 0)
      (𝓝 (((k:ℝ)+1)/(2*a) * (D + 2*0))) :=
    (by fun_prop : Continuous (fun ε : ℝ => ((k:ℝ)+1)/(2*a) * (D + 2*ε))).continuousWithinAt
  simpa using ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin fun _ hp => H _ hp)

end OWMR.Retail
