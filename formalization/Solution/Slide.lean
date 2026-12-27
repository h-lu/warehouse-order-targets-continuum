module

public import Solution.Maximum
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a ε : ℝ} {t : ℕ} {v D : R.Vec}

/-- The slot occupied at time t by the order made at time zero. -/
def slide (t : ℕ) (ε : ℝ) (s : R.State L) : R.State L :=
  (s.1,fun j => s.2 j + if t + j.val = (L:ℕ) then ε else 0)

@[simp] theorem slide_zero (t : ℕ) (s : R.State L) : R.slide t 0 s = s := by
  simp [slide]

@[fun_prop] theorem cont_slide (t : ℕ) (ε : ℝ) :
    Continuous (R.slide (L := L) t ε) := by unfold slide; fun_prop

theorem slide_front (ht : t < (L:ℕ)) (s : R.State L) (ε : ℝ) :
    R.front (R.slide t ε s) = R.front s := by simp [front,slide,ht.ne]

theorem slide_last (s : R.State L) (ε : ℝ) :
    R.front (R.slide L ε s) = R.front s + ε := by simp [front,slide]

theorem tail_slide (s : R.State L) (ε : ℝ) : R.tail (R.slide L ε s) = R.tail s := by
  funext j
  simp [tail,slide]

theorem slide_norm (s : R.State L) (t : ℕ) (ε : ℝ) : ‖R.slide t ε s - s‖ ≤ |ε| := by
  rw [Prod.norm_def]
  refine max_le (by simp [slide]) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_)
  simp only [Prod.snd_sub,Pi.sub_apply,slide,add_sub_cancel_left,Real.norm_eq_abs]
  split <;> simp

theorem slide_first (s : R.State L) (v D : R.Vec) (a ε : ℝ) :
    R.slide 1 ε (R.nextState s (v,a) D) = R.nextState s (v,a+ε) D := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [slide,nextState]
  by_cases h : j.val + 1 < (L:ℕ)
  · simp [h,show 1+j.val ≠ (L:ℕ) by omega]
  · simp [h,show 1+j.val = (L:ℕ) by omega]; ring

theorem slide_next (ht : 0 < t) (s : R.State L) (b : R.Action) (D : R.Vec) (ε : ℝ) :
    R.slide (t+1) ε (R.nextState s b D) = R.nextState (R.slide t ε s) b D := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [slide,nextState]
  by_cases hj : j.val + 1 < (L:ℕ)
  · simp only [dite_eq_left hj,show t+1+j.val = t+(j.val+1) by omega]; ring
  · simp [hj,show t+1+j.val ≠ (L:ℕ) by omega]

theorem slide_allowed (ht : t < (L:ℕ)) (hs : R.slide t ε s ∈ R.fixedSet L a)
    (hv : R.Allowed s (v,a)) : R.Allowed (R.slide t ε s) (v,a) :=
  ⟨⟨⟨by rw [R.slide_front ht]; exact hv.1.1.1,hs.2.1⟩,hv.1.2⟩,hv.2⟩

theorem slide_in (ha : a ≤ 0) (ht : 0 < t) (hl : t < (L:ℕ))
    (hs : R.slide t ε s ∈ R.fixedSet L a) (hv : R.Allowed s (v,a)) (hd : D ∈ R.box) :
    R.slide (t+1) ε (R.nextState s (v,a) D) ∈ R.fixedSet L a := by
  rw [R.slide_next ht]
  exact R.fixed_next ha hs (R.slide_allowed hl hs hv) hd

theorem slide_start (hs : s ∈ R.fixedSet L a) (hv : R.Allowed s (v,a))
    (hp : a+ε ≤ R.back s) (hu : a+ε ≤ 0) (hd : D ∈ R.box) (he : -ε ≤ ∑ i, D i) :
    R.slide 1 ε (R.nextState s (v,a) D) ∈ R.fixedSet L a := by
  rw [R.slide_first]
  refine R.fixed_iff.mpr ⟨R.next_reduced hs.1 (hv.change_p hp) hd,?_,
    R.profile_next (R.fixed_iff.mp hs).2.2 (by simpa using hu) hd⟩
  rw [R.next_back]
  dsimp
  linarith

end OWMR.Retail
