module

public import Solution.Postpone

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

/-- Add just enough to reach the front, using common proportions of the spare caps. -/
def topUp (s : R.State L) (u : R.Vec) : R.Vec :=
  let t := max (R.front s - ∑ i, u i) 0 / (∑ i, (s.1 i - u i))
  fun i => u i + t * (s.1 i - u i)

def refill (s : R.State L) (v : R.Vec) : R.Vec :=
  R.topUp s (fun i => min (v i) (s.1 i))

def adjust (s : R.State L) (a : R.Action) : R.Action :=
  (R.refill s a.1, min a.2 (R.back s))

@[fun_prop] theorem measurable_topUp :
    Measurable (fun x : R.State L × R.Vec => R.topUp x.1 x.2) := by unfold topUp; fun_prop

@[fun_prop] theorem measurable_refill :
    Measurable (fun x : R.State L × R.Vec => R.refill x.1 x.2) :=
  R.measurable_topUp.comp (measurable_fst.prodMk
    (show Measurable (fun x : R.State L × R.Vec => fun i => min (x.2 i) (x.1.1 i)) by fun_prop))

@[fun_prop] theorem measurable_adjust :
    Measurable (fun x : R.Pair L => R.adjust x.1 x.2) :=
  (R.measurable_refill.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (measurable_snd.snd.min (R.cont_back.measurable.comp measurable_fst))

theorem topUp_spec {s : R.State L} (hs : R.Reduced s) {u : R.Vec} (hu : u ≤ s.1) :
    u ≤ R.topUp s u ∧ R.topUp s u ≤ s.1 ∧
    (∑ i, R.topUp s u i) = max (∑ i, u i) (R.front s) := by
  let d := max (R.front s - ∑ i, u i) 0
  let c := ∑ i, (s.1 i - u i)
  have hd : 0 ≤ d := le_max_right _ _
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hu i)
  have hle : d ≤ c := max_le (by
    unfold c
    rw [Finset.sum_sub_distrib]
    exact sub_le_sub hs.1.1 le_rfl) hc
  have hh : d / c ≤ 1 := div_le_one_of_le₀ hle hc
  refine ⟨fun i => le_add_of_nonneg_right (mul_nonneg (div_nonneg hd hc) (sub_nonneg.mpr (hu i))),
    fun i => ?_,?_⟩
  · exact (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr (hu i)) hh)
      (u i)).trans_eq (add_sub_cancel _ _)
  · have h : d / c * c = d := by
      rcases hc.eq_or_lt with h|h
      · rw [← h,mul_zero,le_antisymm (hle.trans h.ge) hd]
      · exact div_mul_cancel₀ _ h.ne'
    unfold topUp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h]
    simp [d,add_max,max_comm]

theorem adjust_spec {s : R.State L} (hs : R.Reduced s) {a : R.Action} (ha : 0 ≤ a.1) :
    R.Allowed s (R.adjust s a) ∧
    (fun i => min (a.1 i) (s.1 i)) ≤ (R.adjust s a).1 ∧
    (∑ i, (R.adjust s a).1 i) = max (∑ i, min (a.1 i) (s.1 i)) (R.front s) := by
  have h := R.topUp_spec hs (u := fun i => min (a.1 i) (s.1 i)) (fun _ => min_le_right _ _)
  exact ⟨⟨⟨⟨(le_max_right _ _).trans_eq h.2.2.symm,min_le_right _ _⟩,h.2.1⟩,
    fun i => (le_min (ha i) (hs.2 i)).trans (h.1 i)⟩,h.1,h.2.2⟩

end OWMR.Retail
