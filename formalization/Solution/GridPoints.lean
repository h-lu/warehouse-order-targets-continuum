module

public import Solution.DynamicLower

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

namespace Control

def point (C : R.Control L) (J i : ℕ) := -R.LA L + (i:ℝ)*C.spacing J

def above (C : R.Control L) (J : ℕ) (x : ℝ) := {p ∈ (C.grid J : Set ℝ) | x ≤ p}

def ceiling (C : R.Control L) (J : ℕ) (x : ℝ) := sInf (C.above J x)

theorem above_finite (C : R.Control L) (J : ℕ) (x : ℝ) : (C.above J x).Finite :=
  (C.grid J).finite_toSet.subset fun _ hp => hp.1

end Control

namespace Ready
variable (H : R.Ready h C)
include H

theorem spacing_pos (hj : 2 ≤ J) : 0 < C.spacing J :=
  div_pos (add_pos H.prep.ppos (R.LA_pos L)) (sub_pos.mpr (by exact_mod_cast hj))

theorem spacing_bound (hj : 2 ≤ J) : C.spacing J ≤ 2*(C.pbar+R.LA L)/(J:ℝ) := by
  have hp : (2:ℝ) ≤ J := by exact_mod_cast hj
  rw [Control.spacing,div_le_div_iff₀ (by linarith) (by linarith)]
  have hm := mul_le_mul_of_nonneg_left hp (add_pos H.prep.ppos (R.LA_pos L)).le
  linarith

theorem points_strict (hj : 2 ≤ J) : StrictMono (C.point J) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (H.spacing_pos hj)) _

theorem grid_card (hj : 2 ≤ J) : (C.grid J).card = J :=
  (Finset.card_image_of_injective _ (H.points_strict hj).injective).trans (Finset.card_range J)

theorem levels_card (hj : 2 ≤ J) : (C.levels h J).card = J := by
  unfold Control.levels
  rw [Finset.card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h),H.grid_card hj]

omit H in
theorem point_last (C : R.Control L) (hj : 2 ≤ J) :
    C.point J (J-1) = C.pbar := by
  have hp : (2:ℝ) ≤ J := by exact_mod_cast hj
  have hn : (J:ℝ)-1 ≠ 0 := by linarith
  unfold Control.point Control.spacing
  rw [Nat.cast_sub (by omega : 1 ≤ J),Nat.cast_one,mul_div_cancel₀ _ hn]
  ring

omit H in
theorem low_point (C : R.Control L) (hj : 2 ≤ J) : -R.LA L ∈ C.grid J :=
  Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),by simp⟩

omit H in
theorem high_point (C : R.Control L) (hj : 2 ≤ J) : C.pbar ∈ C.grid J :=
  Finset.mem_image.mpr ⟨J-1,Finset.mem_range.mpr (by omega),point_last C hj⟩

theorem ceiling_bound (hj : 2 ≤ J) (hp : p ∈ Icc (-R.LA L) C.pbar) :
    C.ceiling J p ∈ C.grid J ∧ C.ceiling J p ∈ Icc p (p+C.spacing J) := by
  have hne : (C.above J p).Nonempty := ⟨_,high_point C hj,hp.2⟩
  have hc : C.ceiling J p ∈ C.above J p := (C.above_finite J p).isCompact.sInf_mem hne
  refine ⟨hc.1,hc.2,?_⟩
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hc.1
  change C.point J i = _ at he
  rcases i with _|i
  · rw [← he,Control.point,Nat.cast_zero,zero_mul,add_zero]
    exact hp.1.trans (le_add_of_nonneg_right (H.spacing_pos hj).le)
  · have hl : C.point J i < p := by
      by_contra! h
      have hmem : C.point J i ∈ C.above J p := ⟨Finset.mem_image.mpr
        ⟨i,Finset.mem_range.mpr ((Nat.lt_succ_self _).trans (Finset.mem_range.mp hi)),rfl⟩,h⟩
      have hle : C.ceiling J p ≤ C.point J i := csInf_le (C.above_finite _ _).bddBelow hmem
      exact ((H.points_strict hj (Nat.lt_succ_self i)).trans_eq he).not_ge hle
    rw [← he,Control.point,Nat.cast_succ]
    unfold Control.point at hl
    linarith

end Ready
end OWMR.Retail
