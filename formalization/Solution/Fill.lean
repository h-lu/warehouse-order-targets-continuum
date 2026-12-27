module

public import Solution.Curvature

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {n : ℕ} {u : Fin n → ℝ} {x : ℝ}

/-- Fill the available components in increasing index order. -/
def takeUp (u : Fin n → ℝ) (x : ℝ) (j : Fin n) : ℝ :=
  min (u j) (max (x - ∑ i ∈ Finset.Iio j, u i) 0)

@[fun_prop] theorem cont_takeUp :
    Continuous (fun q : (Fin n → ℝ) × ℝ => takeUp q.1 q.2) := by
  unfold takeUp; fun_prop

theorem takeUp_range (hu : 0 ≤ u) (x : ℝ) : takeUp u x ∈ Icc 0 u :=
  ⟨fun i => le_min (hu i) (le_max_right _ _),fun _ => min_le_left _ _⟩

theorem takeUp_zero (hu : 0 ≤ u) : takeUp u 0 = 0 := by
  funext j
  rw [takeUp,max_eq_right (sub_nonpos.mpr (Finset.sum_nonneg fun i _ => hu i)),
    min_eq_right (show 0 ≤ u j from hu j)]
  rfl

theorem takeUp_prefix (hu : 0 ≤ u) (hx : 0 ≤ x) (s : Finset (Fin n))
    (hs : ∀ a ∈ s, ∀ b < a, b ∈ s) :
    (∑ i ∈ s, takeUp u x i) = min (∑ i ∈ s, u i) x := by
  induction s using Finset.induction_on_max with
  | empty => simp [hx]
  | insert a s ha ih =>
    have hh : a ∉ s := fun h => (ha _ h).false
    have h₁ : Finset.Iio a = s := by
      ext b
      rw [Finset.mem_Iio]
      exact ⟨fun h => (Finset.mem_insert.mp (hs a (Finset.mem_insert_self ..) b h)).resolve_left h.ne,
        ha _⟩
    have h₂ : ∀ c ∈ s, ∀ b < c, b ∈ s := by
      intro c hc b hb
      rw [← h₁,Finset.mem_Iio]
      exact hb.trans (ha _ hc)
    rw [Finset.sum_insert hh,Finset.sum_insert hh,ih h₂,takeUp,h₁]
    have hn : 0 ≤ u a := hu a
    generalize ∑ i ∈ s, u i = y
    rcases le_total x y with h|h
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),min_eq_right hn,
        min_eq_right (h.trans (le_add_of_nonneg_left hn)),zero_add]
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h),← min_add_add_right,sub_add_cancel]

theorem takeUp_sum (hu : 0 ≤ u) (hx : 0 ≤ x) (hl : x ≤ ∑ i, u i) :
    (∑ i, takeUp u x i) = x :=
  (takeUp_prefix hu hx _ (fun _ _ _ _ => Finset.mem_univ _)).trans (min_eq_right hl)

end OWMR.Retail
