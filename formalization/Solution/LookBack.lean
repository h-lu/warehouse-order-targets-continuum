module

public import Solution.Skip

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


variable {n k j T : ℕ} {z : ℕ → ℝ} {K b : ℝ}

theorem shift_lookback (hk : k ≤ n) (hT : n ≤ T) (hj : j ≤ k) (hz : ∀ i, 0 ≤ z i) :
    ∑ t ∈ Finset.Ico n T, z (t-k+j) ≤ ∑ t ∈ Finset.range T, z t := by
  have hs : Finset.Ico (n-k+j) (T-k+j) ⊆ Finset.range T := fun i hi =>
    Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hz i))
  rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range,
    show T-k+j-(n-k+j) = T-n by omega]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg z (by omega))

theorem lookback_sum (hk : k ≤ n) (hT : n ≤ T) (hz : ∀ i, 0 ≤ z i) (hK : 0 < K)
    (hb : ∀ t ≥ n, b ≤ K * ∑ i ∈ Finset.Icc (t-k) t, z i) :
    ((T:ℝ)-n)*b ≤ K*((k:ℝ)+1)*(∑ i ∈ Finset.range T, z i) := by
  have hl (t) (ht : t ∈ Finset.Ico n T) :
      b ≤ K * ∑ j ∈ Finset.range (k+1), z (t-k+j) := by
    have ht' := (Finset.mem_Ico.mp ht).1
    have h := hb t ht'
    rwa [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,
      show t+1-(t-k) = k+1 by omega] at h
  have h₁ := Finset.sum_le_sum hl
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hT,← Finset.mul_sum,
    Finset.sum_comm] at h₁
  have h₂ := Finset.sum_le_sum (s := Finset.range (k+1))
    (fun j hj => shift_lookback hk hT (show j ≤ k from Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hz)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h₂
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hK.le)

theorem lookback_limit (hk : k ≤ n) (hz : ∀ i, z i ∈ Icc 0 1) (hK : 0 < K)
    (hb : ∀ t ≥ n, b ≤ K * ∑ i ∈ Finset.Icc (t-k) t, z i) :
    b ≤ K*((k:ℝ)+1)*limsup (fun T : ℕ => (∑ i ∈ Finset.range T, z i)/(T:ℝ)) atTop := by
  let M := K*((k:ℝ)+1)
  have hp : 0 < M := by unfold M; positivity
  have hu : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℕ => (∑ i ∈ Finset.range T, z i)/(T:ℝ)) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop 0] with T ht
    rw [div_le_iff₀ (by positivity : (0:ℝ) < T),one_mul]
    simpa using Finset.sum_le_sum (s := Finset.range T) (fun i _ => (hz i).2)
  rw [← div_le_iff₀' hp]
  apply le_limsup_of_le hu
  intro a ha
  rw [div_le_iff₀' hp]
  have ht : Tendsto (fun T : ℕ => b - (n:ℝ)*b/(T:ℝ)) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).sub
      (tendsto_const_nhds (x := (n:ℝ)*b) |>.div_atTop tendsto_natCast_atTop_atTop)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n,eventually_gt_atTop 0,ha] with T hT hp' h
  have hT' : (0:ℝ) < T := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hp.le)
  rw [← mul_div_assoc,sub_div' hT'.ne',div_le_div_iff_of_pos_right hT']
  have h₁ := lookback_sum hk hT (fun i => (hz i).1) hK hb
  unfold M
  linarith

end OWMR.Retail
