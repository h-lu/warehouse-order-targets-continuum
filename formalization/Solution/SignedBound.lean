module

public import Solution.Stationary

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h : ℝ}

theorem Gi_right (i : Fin R.n) (x : ℝ) : R.H i * (x - R.endpoint i) ≤ R.Gi i x := by
  have hd := (R.diff_Gi i (R.endpoint i)).hasDerivAt
  rw [R.deriv_Gi_high i le_rfl] at hd
  exact (le_add_of_nonneg_left (R.Gi_nonneg i _)).trans (support_line (R.convex_Gi i) hd x)

theorem Gi_signed (hh : h ∈ R.rates) (i : Fin R.n) (v : ℝ) :
    min h R.Pmin * (|v| - R.endpoint i) ≤ R.Gi i (R.u i h - v) := by
  have hp := (lt_min hh.1 R.Pmin_pos).le
  have hu := R.u_mem i (R.price_of_rate hh)
  rcases le_total 0 v with h'|h'
  · rw [abs_of_nonneg h']
    refine le_trans ?_ (R.Gi_lower i _ hp (min_le_right _ _))
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hp
  rw [abs_of_nonpos h']
  by_cases hb : -v ≤ R.endpoint i
  · exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hb)).trans (R.Gi_nonneg i _)
  refine le_trans ?_ (R.Gi_right i _)
  exact mul_le_mul ((min_le_left _ _).trans (hh.2.trans (R.Hmin_le i)))
    (by linarith [hu.1]) (by linarith) (R.positive i).2.1.le

def totalEnd := ∑ i, R.endpoint i

theorem totalEnd_nonneg : 0 ≤ R.totalEnd := Finset.sum_nonneg fun i _ => (R.endpoint_pos i).le

theorem signed_growth (hh : h ∈ R.rates) {b : ℝ} {v : R.Vec} (hb : b ≤ ∑ i, v i) :
    (∑ i, |v i|) + ((∑ i, v i) - b) ≤ R.totalEnd + (min h R.Pmin)⁻¹ * R.allocationCost h b v := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => R.Gi_signed hh i (v i))
  rw [← Finset.mul_sum,Finset.sum_sub_distrib] at hs
  rw [add_comm R.totalEnd,← sub_le_iff_le_add,le_inv_mul_iff₀ (lt_min hh.1 R.Pmin_pos),
    R.allocation_identity]
  unfold totalEnd
  linarith [mul_le_mul_of_nonneg_right (min_le_left h R.Pmin) (sub_nonneg.mpr hb)]

theorem signed_controls (hh : h ∈ R.rates) {q : R.Pair L} (ha : R.Free q.1 q.2) :
    let B := R.totalEnd + (min h R.Pmin)⁻¹ * R.cost h q.1 q.2
    |R.front q.1| ≤ B ∧ ∀ i, |q.2.1 i| ≤ B := by
  have hb := R.signed_growth hh ha.1
  have hs := Finset.abs_sum_le_sum_abs q.2.1 Finset.univ
  refine ⟨le_trans ?_ hb,fun i => le_trans ?_ hb⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2,ha.1]⟩
  · exact (Finset.single_le_sum (f := fun j => |q.2.1 j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (sub_nonneg.mpr ha.1))

theorem pair_bound {q : R.Pair L} {M : ℝ} (hs : R.PhysicalState q.1)
    (ha : R.Free q.1 q.2) (hr : ∀ i, |q.1.1 i| ≤ M) (hb : |R.front q.1| ≤ M)
    (hv : ∀ i, |q.2.1 i| ≤ M) (hp : |q.2.2| ≤ M) : ‖q‖ ≤ M := by
  have hm := (abs_nonneg _).trans hp
  have hbi (i : Fin L) : |q.1.2 i| ≤ M :=
    abs_le.mpr ⟨(abs_le.mp hp).1.trans (ha.2.trans (R.back_le_at hs i)),
      (R.front_le_at hs i).trans (abs_le.mp hb).2⟩
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hm,Real.norm_eq_abs]
  exact ⟨⟨hr,hbi⟩,hv,hp⟩

end OWMR.Retail
