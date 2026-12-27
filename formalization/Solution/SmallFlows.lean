module

public import Solution.TogetherFlows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {x y : R.Pair L}
  {u v : R.Out} {p e ρ : ℝ}

structure FlowSplit (u v : R.Out) (p : ℝ) : Prop where
  nonneg : 0 ≤ v
  sum : (∑ j, v j) = p
  preserves : ∀ j, u j = 0 → v j = 0

theorem raised_flow (hu : 0 ≤ u) (hp : 0 < ∑ i, u i) (he : e < 0) :
    ∃ i, R.smallFlows u e = (fun j => u j - if j = i then e else 0) ∧ 0 < u i := by
  classical
  let S := Finset.univ.filter (fun i => 0 < u i)
  have hn : S.Nonempty := by
    by_contra h
    refine hp.not_ge (Finset.sum_nonpos (fun j _ => le_of_not_gt fun hj => ?_))
    exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := S.min' hn
  have hi : 0 < u i := (Finset.mem_filter.mp (S.min'_mem hn)).2
  have hl (j) (hj : 0 < u j) : i ≤ j :=
    S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨i,?_,hi⟩
  have heq (j) : (0 < u j ∧ ∀ k < j, u k = 0) ↔ j = i := by
    constructor
    · rintro ⟨hj,ha⟩
      exact le_antisymm (le_of_not_gt (fun h => hi.ne' (ha i h))) (hl j hj)
    rintro rfl
    exact ⟨hi,fun k hk => le_antisymm
      (le_of_not_gt fun he => hk.not_ge (hl k he)) (hu k)⟩
  simp only [smallFlows,ite_eq_right he.not_ge,heq]

theorem small_feasible (hu : 0 ≤ u) (hp : 0 ≤ p) (hz : (∑ i, u i) = 0 → p = 0)
    (he : e = (∑ j, u j) - p) :
    R.FlowSplit u (R.smallFlows u e) p ∧
      (∑ j, max (-(u j - R.smallFlows u e j)) 0) = max (-e) 0 := by
  rcases le_or_gt 0 e with hn|hn
  · have hc : e ≤ ∑ i, u i := by linarith
    have hr : R.fill u e ∈ Icc 0 u := takeUp_range hu _
    have hs : (∑ i, R.fill u e i) = e := takeUp_sum hu hn hc
    rw [smallFlows,ite_eq_left hn]
    refine ⟨⟨sub_nonneg.mpr hr.2,?_,fun i hi => ?_⟩,?_⟩
    · simp only [Pi.sub_apply,Finset.sum_sub_distrib,hs]
      linarith
    · have hv : R.fill u e i = 0 := le_antisymm ((hr.2 i).trans_eq hi) (hr.1 i)
      simp [hi,hv]
    · rw [max_eq_right (neg_nonpos.mpr hn)]
      apply Finset.sum_eq_zero
      intro i _
      rw [Pi.sub_apply,sub_sub_cancel,max_eq_right (neg_nonpos.mpr (hr.1 i))]
  have ht : 0 < ∑ i, u i := by
    have ht := Finset.sum_nonneg (s := Finset.univ) (fun j _ => show 0 ≤ u j from hu j)
    exact ht.lt_of_ne (fun h => by linarith [hz h.symm])
  obtain ⟨i,hi,h₀⟩ := R.raised_flow hu ht hn
  rw [hi]
  refine ⟨⟨fun j => ?_,?_,fun j hj => ?_⟩,?_⟩
  · dsimp only
    split
    · exact sub_nonneg.mpr (hn.le.trans (hu j))
    · exact sub_nonneg.mpr (hu j)
  · rw [Finset.sum_sub_distrib]
    simp
    linarith
  · have hji : j ≠ i := fun h => h₀.ne' (h ▸ hj)
    simp [hji,hj]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hji
    simp [hji]

end OWMR.Retail
