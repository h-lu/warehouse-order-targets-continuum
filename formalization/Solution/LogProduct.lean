module

public import Solution.BoundedMean

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {c p β : R.Vec} {δ : ℝ} {q : Fin R.n → ℝ → ℝ} {L : ℕ}

theorem box_mono {η δ : ℝ} (h : η ≤ δ) (L : ℕ) :
    R.smallBox L η ⊆ R.smallBox L δ :=
  fun _ hx j i => ⟨(hx j i).1, (hx j i).2.trans h⟩

theorem product_pos (h : R.Ratios c p β δ q) {x : Fin L → R.Vec}
    (hx : x ∈ R.smallBox L δ) : 0 < R.productRatio δ q L x := by
  rw [productRatio, indicator_of_mem hx]
  exact Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (h.2.2 i).2.1 _ (hx j i)

theorem log_product (h : R.Ratios c p β δ q) {x : Fin L → R.Vec}
    (hx : x ∈ R.smallBox L δ) :
    Real.log (R.productRatio δ q L x) = ∑ j, ∑ i, Real.log (q i (x j i)) := by
  have hp (j i) := (h.2.2 i).2.1 _ (hx j i)
  rw [productRatio, indicator_of_mem hx,
    Real.log_prod (fun j _ => (Finset.prod_pos fun i _ => hp j i).ne')]
  exact Finset.sum_congr rfl fun j _ => Real.log_prod fun i _ => (hp j i).ne'

theorem product_bound (h : R.Ratios c p β δ q) {C : ℝ} (hC : 0 < C)
    (hu : ∀ i, ∀ x ∈ Ioc 0 δ, |Real.log (q i x)| ≤ C*x) (L : ℕ) :
    ∀ᵐ x ∂R.normalized c p L, R.productRatio δ q L x ∈ Icc 0 (Real.exp (C * R.d)) := by
  filter_upwards [R.normalized_ae c p L] with x hx
  by_cases hbox : x ∈ R.smallBox L δ
  · have hp := R.product_pos h hbox
    refine ⟨hp.le, (Real.log_le_iff_le_exp hp).mp ?_⟩
    rw [R.log_product h hbox]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1.2 hC.le)
    simp only [X,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (hu i _ (hbox j i))
  · rw [productRatio,indicator_of_notMem hbox]
    exact ⟨le_rfl,(Real.exp_pos _).le⟩

theorem log_total_error (h : R.Ratios c p β δ q) {η ε : ℝ}
    (hη : η ≤ δ) (he : 0 < ε)
    (hu : ∀ i, ∀ x ∈ Ioc 0 η, |Real.log (q i x) - β i*x| ≤ ε*x)
    {x : Fin L → R.Vec} (hx : x ∈ R.simplex L) (hbox : x ∈ R.smallBox L η) :
    |Real.log (R.productRatio δ q L x) - ∑ i, β i * R.row i L x| ≤ ε * R.d := by
  rw [R.log_product h (R.box_mono hη L hbox)]
  have heq : (∑ i, β i * R.row i L x) = ∑ j, ∑ i, β i * x j i := by
    simp only [row, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [heq, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.2 he.le)
  simp only [X, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hu i _ (hbox j i)))

theorem log_concentrates (h : R.Ratios c p β δ q) :
    R.Concentrates (R.normalized c p)
      (fun L x => Real.log (R.productRatio δ q L x) - ∑ i, β i * R.row i L x) 0 := by
  intro ε he
  have ha := div_pos (half_pos he) R.d_pos
  obtain ⟨η,hη,hu⟩ := R.log_ratio_error h ha
  refine vanish_mono (R.smallBox_limit h.1 η hη.1) fun L => ?_
  filter_upwards [R.normalized_ae c p L] with x hx
  intro hh hbox
  have hb := R.log_total_error h hη.2 ha hu hx.1 hbox
  rw [div_mul_cancel₀ _ R.d_pos.ne'] at hb
  exact (show ε ≤ _ from by simpa only [mem_ofPred_eq,sub_zero] using hh).not_gt
    (hb.trans_lt (half_lt_self he))

end OWMR.Retail
