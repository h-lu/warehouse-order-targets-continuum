module

public import Solution.GridPoints

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

namespace Control
variable (C)

theorem meas_ceiling (hj : 2 ≤ J) (hd : 0 ≤ C.spacing J) : Measurable (C.ceiling J) := by
  let g := fun x => C.ceiling J (min x C.pbar)
  have hm : Monotone g := by
    intro x y he
    have hn : (C.above J (min y C.pbar)).Nonempty :=
      ⟨C.pbar,Ready.high_point C hj,min_le_right _ _⟩
    exact csInf_le_csInf (C.above_finite _ _).bddBelow hn (fun _ hp =>
      ⟨hp.1,(min_le_min he le_rfl).trans hp.2⟩)
  have hl (u) (hu : u ∈ C.grid J) (hd : 0 ≤ C.spacing J) : u ≤ C.pbar := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have ht : i ≤ J-1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hd) _).trans_eq
      (Ready.point_last C hj)
  have he : C.ceiling J = fun x => if x ≤ C.pbar then g x else 0 := by
    funext x
    split
    · rename_i h
      simp [g,min_eq_left h]
    · rename_i h
      have hn : C.above J x = ∅ := eq_empty_of_forall_notMem fun u hu =>
        h (hu.2.trans (hl u hu.1 hd))
      rw [ceiling,hn,Real.sInf_empty]
  rw [he]
  exact Measurable.ite measurableSet_Iic hm.measurable measurable_const

end Control

theorem Ready.rounding (H : R.Ready h C) (hj : 2 ≤ J) (hs : s ∈ C.bandSet)
    (he : e ∈ Icc 0 (C.spacing J)) (hb : R.back t = R.back s + e) :
    C.roundP J s t - (C.f s).2 ∈ Icc 0 (C.spacing J) ∧
      C.roundP J s t ≤ R.back t ∧
      (C.roundP J s t < R.back t → C.roundP J s t ∈ C.grid J) ∧
      (C.q s = 0 → C.roundP J s t = R.back t) := by
  have hq := (H.prep.feasible hs.1.1).1.1.2
  have ht : (C.f s).2 ≤ R.back t := hq.trans (hb ▸ le_add_of_nonneg_right he.1)
  by_cases h : 0 < C.q s
  · obtain ⟨hm,h₁,h₂⟩ := H.ceiling_bound hj (H.p_range hs)
    have hu : C.roundP J s t = min (R.back t) (C.ceiling J (C.f s).2) := ite_eq_left h
    rw [hu]
    exact ⟨⟨sub_nonneg.mpr (le_min ht h₁),by linarith [min_le_right (R.back t) (C.ceiling J (C.f s).2)]⟩,min_le_left _ _,fun h' =>
        by rw [min_eq_right ((min_lt_iff.mp h').resolve_left (lt_irrefl _)).le]; exact hm,
      fun hl => (h.ne' hl).elim⟩
  have hu : C.roundP J s t = R.back t := ite_eq_right h
  have hz : R.back s = (C.f s).2 := le_antisymm (sub_nonpos.mp (le_of_not_gt h)) hq
  rw [hu,hb,hz,add_sub_cancel_left]
  exact ⟨he,le_rfl,fun hx => (lt_irrefl _ hx).elim,fun _ => rfl⟩

end OWMR.Retail
