module

public import Solution.SmallFlows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {x y : R.Pair L}
  {u v : R.Out} {p e ρ : ℝ}

theorem large_feasible (hp : 0 ≤ p) (he : 0 ≤ e) (hs : (∑ j, v j) = p + e) :
    R.FlowSplit v (R.largeFlows v e) p ∧
      ∀ i, max (-(v i - R.largeFlows v e i)) 0 = max (-v i) 0 := by
  let a := fun i => min (v i) 0
  let b := fun i => max (v i) 0
  have ha : ∑ i, a i ≤ 0 := Finset.sum_nonpos (fun _ _ => min_le_right _ _)
  have hb : 0 ≤ b := fun _ => le_max_right _ _
  have ht (i) : a i + b i = v i := (min_add_max _ _).trans (add_zero _)
  have hh : (∑ i, a i) + ∑ i, b i = p + e :=
    (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl (fun i _ => ht i))).trans hs
  let z := R.fill b (e-∑ i, a i)
  have hr : z ∈ Icc 0 b := takeUp_range hb _
  have hz : ∑ i, z i = e-∑ i, a i := takeUp_sum hb (by linarith) (by linarith)
  change R.FlowSplit v (v-(a+z)) p ∧ ∀ i, max (-(v i - (v-(a+z)) i)) 0 = max (-v i) 0
  have h₀ (i) (hi : v i ≤ 0) : z i = 0 := le_antisymm
    ((hr.2 i).trans_eq (max_eq_right hi)) (hr.1 i)
  refine ⟨⟨sub_nonneg.mpr (fun i => (add_le_add_right (hr.2 i) _).trans_eq (ht i)),
    ?_,fun i hi => ?_⟩,fun i => ?_⟩
  · simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,hz]
    linarith
  · simp [h₀ _ hi.le,a,hi]
  · rw [Pi.sub_apply,sub_sub_cancel,Pi.add_apply]
    rcases le_total (v i) 0 with hi|hi
    · rw [h₀ _ hi,add_zero,show a i = v i from min_eq_left hi]
    rw [show a i = 0 from min_eq_right hi,zero_add,max_eq_right (neg_nonpos.mpr (hr.1 i)),
      max_eq_right (neg_nonpos.mpr hi)]

theorem flowBounds_zero (u v : R.Out) : R.flowBounds u v 0 = u 0 := by simp [flowBounds]
theorem flowBounds_succ (u v : R.Out) (i : Fin R.n) :
    R.flowBounds u v i.succ = R.ships u i + R.ships v i := by simp [flowBounds]

theorem neg_decrease (u v : R.Out) (hρ : 0 < ρ) (hm : ∀ i, ρ ≤ R.ships u i) :
    ∑ i, max (-(R.ships u i + R.ships v i)) 0 ≤ max (R.massNeg v - ρ) 0 := by
  let f := fun i => max (-(R.ships u i + R.ships v i)) 0
  by_cases hn : ∃ i, 0 < f i
  · obtain ⟨j,hj⟩ := hn
    have ht (i) (_ : i ∈ Finset.univ) :
        f i + (if i = j then ρ else 0) ≤ max (-R.ships v i) 0 := by
      by_cases hi : i = j
      · subst i
        have hy : 0 < -(R.ships u j + R.ships v j) := (lt_max_iff.mp hj).resolve_right (lt_irrefl _)
        rw [ite_eq_left rfl,show f j = _ from max_eq_left hy.le]
        exact le_trans (by linarith [hm j] : -(R.ships u j + R.ships v j) + ρ ≤ -R.ships v j)
          (le_max_left _ _)
      rw [ite_eq_right hi,add_zero]
      exact max_le_max (by linarith [hm i]) le_rfl
    have hl := Finset.sum_le_sum ht
    rw [Finset.sum_add_distrib] at hl
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hl
    apply le_max_of_le_left
    rw [le_sub_iff_add_le,R.massNeg_split]
    exact hl.trans (le_add_of_nonneg_left (le_max_right _ _))
  push Not at hn
  exact (Finset.sum_nonpos (fun i _ => hn i)).trans (le_max_right _ _)

end OWMR.Retail
