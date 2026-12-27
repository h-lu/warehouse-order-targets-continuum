module

public import Solution.Slack

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {I : Set ℝ} {h : ℝ} {L : ℕ+}

theorem RateRange.rate (H : R.RateRange I) (hh : h ∈ I) : h ∈ R.rates := by
  rcases H with ⟨g,hg,rfl⟩|⟨l,u,hl,_,hu,rfl⟩
  · exact (mem_singleton_iff.mp hh).symm ▸ hg
  · exact ⟨hl.trans_le hh.1,hh.2.trans hu.le⟩

theorem RateRange.coercive (H : R.RateRange I) :
    ∃ d, 0 < d ∧ ∀ h ∈ I, (min h R.Pmin)⁻¹ ≤ d := by
  rcases H with ⟨g,hg,rfl⟩|⟨l,u,hl,_,_,rfl⟩
  · exact ⟨_,inv_pos.mpr (lt_min hg.1 R.Pmin_pos),fun _ h => by
      rw [mem_singleton_iff.mp h]⟩
  · exact ⟨_,inv_pos.mpr (lt_min hl R.Pmin_pos),fun _ h =>
      inv_anti₀ (lt_min hl R.Pmin_pos) (min_le_min h.1 le_rfl)⟩

variable (R)

theorem ref_bounded : ∃ C, 0 ≤ C ∧ ∀ h ∈ R.rates, R.refCost h ≤ C := by
  choose K hK using fun i => (isCompact_Icc (a := 0) (b := R.endpoint i)).exists_bound_of_continuousOn
    (R.cont_Gi i).continuousOn
  have hb (h : ℝ) (hh : h ∈ R.rates) : R.refCost h ≤ ∑ i, K i :=
    Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hK _ _ (R.u_mem i (R.price_of_rate hh)))
  exact ⟨_,(R.ref_nonneg _).trans (hb R.Hmin ⟨R.Hmin_pos,le_rfl⟩),hb⟩

def costCeiling (B : ℝ) : ℝ := R.ref_bounded.choose + R.slope R.Hmin * B

theorem Hmin_rate : R.Hmin ∈ R.rates := ⟨R.Hmin_pos,le_rfl⟩

theorem ceiling_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ R.costCeiling B :=
  add_nonneg R.ref_bounded.choose_spec.1 (mul_nonneg (R.slope_nonneg R.Hmin_rate) hB)

theorem ceiling (hh : h ∈ R.rates) {B : ℝ} (hB : 0 ≤ B) :
    R.refCost h + R.slope h * B ≤ R.costCeiling B :=
  add_le_add (R.ref_bounded.choose_spec.2 _ hh)
    (mul_le_mul_of_nonneg_right (add_le_add
      (Finset.sum_le_sum fun _ _ => add_le_add_right hh.2 _) hh.2) hB)

theorem wait_uniform (hh : h ∈ R.rates) : R.waitSlope h ≤ R.waitSlope R.Hmin :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (add_le_add_right hh.2 _) (R.positive i).1.le

theorem allocation_ceiling (hh : h ∈ R.rates) {b B : ℝ} {v : R.Vec} (hv : 0 ≤ v)
    (hu : ∀ i, v i ≤ B) (hb : |b| ≤ B) :
    R.allocationCost h b v ≤ R.costCeiling B := by
  refine le_trans ?_ (R.ceiling hh ((abs_nonneg _).trans hb))
  rw [allocationCost,sub_eq_add_neg,← mul_neg,slope,add_mul,Finset.sum_mul,← add_assoc]
  exact add_le_add (add_le_add_right (Finset.sum_le_sum fun i _ =>
    (R.phi_upper i h (hv i)).trans (mul_le_mul_of_nonneg_left (hu i)
      (add_nonneg (R.positive i).2.2.le hh.1.le))) _)
    (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) hh.1.le)

theorem action_bound (hh : h ∈ R.rates) {q : R.Pair L} (ha : R.Allowed q.1 q.2)
    {d C : ℝ} (hd : (min h R.Pmin)⁻¹ ≤ d) (hc : R.cost h q.1 q.2 ≤ C) :
    (∑ i, q.2.1 i) ≤ R.totalEnd + d * C ∧ |R.front q.1| ≤ R.totalEnd + d*C := by
  have he := add_le_add_right (mul_le_mul hd hc (R.cost_nonneg hh ha.1.1)
    ((inv_pos.mpr (lt_min hh.1 R.Pmin_pos)).le.trans hd)) R.totalEnd
  refine ⟨?_,(R.signed_controls (q := q) hh ha.1.1).1.trans he⟩
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => le_abs_self (q.2.1 i)).trans
    ((le_add_of_nonneg_right (sub_nonneg.mpr ha.1.1.1)).trans
      ((R.signed_growth hh ha.1.1.1).trans he))

end OWMR.Retail
