module

public import Solution.Entry

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem block_cover {k t : ℕ} (hk : 0 < k) (ht : k < t) :
    ∃ n : ℕ, n*k < t ∧ t ≤ (2*k)*n := by
  let n := (t-1)/k
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hk).mpr (by simpa using Nat.le_sub_one_of_lt ht)
  have h1 : n*k ≤ t-1 := Nat.div_mul_le_self _ _
  have h2 : t-1 < n*k+k := Nat.lt_div_mul_add hk
  have h3 : k ≤ n*k := Nat.le_mul_of_pos_left _ hn
  refine ⟨n,by omega,?_⟩
  rw [mul_assoc, Nat.mul_comm k n]
  omega

theorem BlockTail.moment {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {τ : X → ℕ} (h : BlockTail μ τ) (p : ℕ) :
    Integrable (fun x => (τ x : ℝ)^p) μ := by
  obtain ⟨hm,k,θ,hk,hθ,hb⟩ := h
  let s := fun n : ℕ => {x | n*k < τ x}
  have hs (n) : MeasurableSet (s n) := measurableSet_lt measurable_const hm
  let C := fun n : ℕ => (((2*k*n:ℕ) : ℝ))^p
  let f := fun n : ℕ => (s n).indicator (fun _ => ENNReal.ofReal (C n))
  have hf (n) : Measurable (f n) := measurable_const.indicator (hs n)
  have hn (n) : 0 ≤ C n := pow_nonneg (Nat.cast_nonneg _) _
  have ht : Summable fun n => C n * θ^n := by
    have hθ' : ‖θ‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hθ.1] using hθ.2
    simpa [C,mul_pow,mul_assoc] using (summable_pow_mul_geometric_of_norm_lt_one p hθ').mul_left
      (((2*k:ℕ) : ℝ)^p)
  have hsum : (∫⁻ x, ∑' n, f n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n, C n * θ^n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (hn n) (pow_nonneg hθ.1 _)) ht]
    apply tsum_le_tsum
    intro n
    change (∫⁻ x, f n x ∂μ) ≤ ENNReal.ofReal (C n * θ^n)
    unfold f
    rw [lintegral_indicator_const (hs n),ENNReal.ofReal_mul (hn n)]
    exact mul_le_mul_right (hb n) _
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall fun _ => pow_nonneg (Nat.cast_nonneg _) _)).mp
  have hfin : (∫⁻ x, ENNReal.ofReal ((k:ℝ)^p) + ∑' n, f n x ∂μ) ≠ ∞ := by
    rw [lintegral_add_left measurable_const]
    simp [hsum]
  refine ne_top_of_le_ne_top hfin (lintegral_mono fun x => ?_)
  rcases le_or_gt (τ x) k with he|he
  · exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr he) p)) le_self_add
  obtain ⟨n,h1,h2⟩ := block_cover hk he
  have ha : f n x ≤ ∑' j, f j x := le_tsum (fun j => f j x) n
  unfold f at ha
  rw [indicator_of_mem (show x ∈ s n from h1)] at ha
  exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr h2) p)) (ha.trans le_add_self)

end OWMR.Retail
