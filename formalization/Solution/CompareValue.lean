module

public import Solution.Boundary

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem weighted_difference {x y : ℕ → ℝ} {T : ℕ} {c β : ℝ}
    (hβ : β ∈ Ico 0 1) (hc : 0 ≤ c)
    (he : ∀ j, |x j - y j| ≤ c ∧ (T ≤ j → x j = y j)) :
    ∑' j, ENNReal.ofReal (β^j * y j) ≤
      ∑' j, ENNReal.ofReal (β^j * x j) + ENNReal.ofReal c * (T:ℝ≥0∞) := by
  let f := fun j : ℕ => if j < T then ENNReal.ofReal c else 0
  have hf : ∑' j, f j = ENNReal.ofReal c * (T:ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range T) (fun j hj => ite_eq_right (show ¬ j < T by simpa using hj))]
    calc
      _ = ∑ _j ∈ Finset.range T, ENNReal.ofReal c :=
        Finset.sum_congr rfl (fun _ hj => ite_eq_left (Finset.mem_range.mp hj))
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  rw [← hf,← tsum_add]
  refine tsum_le_tsum fun j => ?_
  rcases lt_or_ge j T with hj|hj
  · unfold f
    rw [ite_eq_left hj]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have h0 := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp (he j).1).2 (pow_nonneg hβ.1 j)
    linarith [mul_le_of_le_one_left hc (pow_le_one₀ hβ.1 hβ.2.le (n := j))]
  · rw [(he j).2 hj]
    exact le_add_right le_rfl

variable (R : Retail) {L : ℕ+} {z : Seed} {h β m K : ℝ} {s t : R.State L}
  {π ρ : R.Plan L z} {V : R.State L → ℝ}

theorem value_difference (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1)
    (H : R.DiscountFacts h β m V) (hs : R.Reduced s) (ht : R.Reduced t)
    (he : R.discounted h β s π = ENNReal.ofReal (V s))
    (hρ : R.Follows R.Reduced R.Allowed t ρ) (hK : 0 ≤ K)
    {τ : z.Ω × (ℕ → R.Vec) → ℕ} (hm : Measurable τ)
    (hτ : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂R.experiment z) ≤ ENNReal.ofReal K)
    (hb : ∀ᵐ ω ∂R.experiment z, ∀ j, let x := R.path s π ω j
                                    let y := R.path t ρ ω j
                                    |R.cost h x.1 x.2 - R.cost h y.1 y.2| ≤ K * ‖s-t‖ ∧
                                    (τ ω ≤ j → x = y)) :
    V t - V s ≤ (K*K) * ‖s-t‖ := by
  let c := K * ‖s-t‖
  have hc : 0 ≤ c := mul_nonneg hK (norm_nonneg _)
  have hle : R.discounted h β t ρ ≤ R.discounted h β s π +
      ENNReal.ofReal c * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂R.experiment z) := by
    have hg : Measurable (fun ω => (τ ω : ℝ≥0∞)) := by fun_prop
    unfold discounted
    rw [← lintegral_const_mul _ hg,← lintegral_add_right _
      (show Measurable (fun ω => ENNReal.ofReal c * (τ ω:ℝ≥0∞)) by fun_prop)]
    refine lintegral_mono_ae (hb.mono fun ω hω => weighted_difference hβ hc (fun j => ?_))
    exact ⟨(hω j).1,fun hj => congrArg (fun q : R.Pair L => R.cost h q.1 q.2) ((hω j).2 hj)⟩
  rw [he] at hle
  have h₁ := ((R.discount_lower hh hβ ht hρ).trans hle).trans
    (add_le_add_right (mul_le_mul_right hτ _) _)
  rw [← H.unique hh hβ ht,← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add (H.nonneg hs)
    (mul_nonneg hc hK),ENNReal.ofReal_le_ofReal_iff (add_nonneg (H.nonneg hs)
      (mul_nonneg hc hK))] at h₁
  unfold c at h₁
  linarith

end OWMR.Retail
