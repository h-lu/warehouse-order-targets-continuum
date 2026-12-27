module

public import Solution.BoundaryBellman

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a : R.Action}
    {h C : ℝ} {F : ℕ → R.State L → ℝ} {n : ℕ}

def trimAt (C : ℝ) (a : R.Action) : R.Action := (fun i => min (a.1 i) C,a.2)

theorem trim_allowed (hC : 0 ≤ C) (hs : R.Profile C s) (ha : R.Allowed s a)
    (he : t.2 = s.2) (ht : ∀ i, min (s.1 i) C ≤ t.1 i) :
    R.Allowed t (R.trimAt C a) := by
  have h₁ : R.front t = R.front s := congrFun he _
  have h₂ : R.back t = R.back s := congrFun he _
  have hn : 0 ≤ (R.trimAt C a).1 := fun i => le_min (ha.2 i) hC
  refine ⟨⟨⟨?_,ha.1.1.2.trans_eq h₂.symm⟩,
    fun i => (min_le_min (ha.1.2 i) le_rfl).trans (ht i)⟩,hn⟩
  rw [h₁]
  by_cases hc : ∀ i, a.1 i ≤ C
  · simpa only [trimAt,min_eq_left (hc _)] using ha.1.1.1
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  exact hs.front.trans ((min_eq_right hi.le).ge.trans (R.coord_le_sum hn i))

theorem trimAt_cost (hh : h ∈ R.rates) (hC : 0 ≤ C) (ha : R.Allowed s a) (he : t.2 = s.2) :
    R.cost h t (R.trimAt C a) ≤ R.cost h s a ∧
      (R.cost h s a ≤ R.cost h t (R.trimAt C a) → ∀ i, a.1 i ≤ C) := by
  have hf : R.front t = R.front s := congrFun he _
  have hn i : (R.trimAt C a).1 i ∈ Ici 0 := le_min (ha.2 i) hC
  have hle i : R.phi h i ((R.trimAt C a).1 i) ≤ R.phi h i (a.1 i) :=
    (R.phi_strict i hh).monotoneOn (hn i) (ha.2 i) (min_le_left _ _)
  simp only [cost,allocationCost,hf,sub_le_sub_iff_right,add_le_add_iff_left]
  refine ⟨Finset.sum_le_sum fun i _ => hle i,fun ht i => ?_⟩
  by_contra! hi
  exact (Finset.sum_lt_sum (fun i _ => hle i)
    ⟨i,Finset.mem_univ _,R.phi_strict i hh (hn i) (ha.2 i)
      ((min_le_right _ _).trans_lt hi)⟩).not_ge ht

theorem trim_next (_ha : R.Allowed s a) (he : t.2 = s.2) {D : R.Vec} (hd : D ∈ R.box) (C : ℝ) :
    (R.nextState t (R.trimAt C a) D).2 = (R.nextState s a D).2 ∧
    ∀ i, min ((R.nextState s a D).1 i) C ≤ (R.nextState t (R.trimAt C a) D).1 i := by
  refine ⟨by simp only [nextState,he,trimAt],fun i => ?_⟩
  simp only [nextState,trimAt,Pi.add_apply,← min_add_add_right]
  exact min_le_min le_rfl (le_add_of_nonneg_right (hd.1 i))

end OWMR.Retail
