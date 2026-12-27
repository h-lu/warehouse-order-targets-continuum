module

public import Solution.DiscreteGap

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {s : R.State L} {x y : ℝ} {n j : ℕ} {D : ℕ → R.Vec}

namespace Control
variable (C)

theorem update_mid (s : R.State L) (D : R.Vec) (i : Fin R.n) (x y : ℝ) :
    C.update s (Function.update D i ((x+y)/2)) =
      (1/2:ℝ) • (C.update s (Function.update D i x) + C.update s (Function.update D i y)) := by
  refine Prod.ext (funext fun k => ?_) (funext fun j => ?_)
  · by_cases he : k = i
    · simp [update,nextState,he]; ring
    · simp [update,nextState,Function.update_of_ne he]; ring
  · simp only [update,nextState,Prod.smul_snd,Prod.snd_add,Pi.smul_apply,Pi.add_apply,
      smul_eq_mul,R.total_update]
    ring

theorem update_dist (s : R.State L) (D : R.Vec) (i : Fin R.n) (x y : ℝ) :
    ‖C.update s (Function.update D i x) - C.update s (Function.update D i y)‖ ≤ |x-y| := by
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  constructor
  · intro k
    by_cases he : k = i
    · simp [update,nextState,he]
    · simp [update,nextState,Function.update_of_ne he]
  intro j
  simp [update,nextState,R.total_update]

end Control

namespace WordData
variable (W)

def cut := W.date.val+1
def remaining := C.m+W.k-W.cut

theorem cut_le : W.cut ≤ C.m+W.k := W.date.isLt
theorem count : W.cut+W.remaining = C.m+W.k := Nat.add_sub_of_le W.cut_le

def successor (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (x : ℝ) : R.State L :=
  C.after s (W.replace w x) W.cut

theorem before (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (x : ℝ) :
    C.after s (W.replace w x) W.date.val = C.after s w W.date.val := by
  apply C.walk_agree _ rfl
  intro j hj
  have hj' := hj.trans W.date.isLt
  have he : (⟨j,hj'⟩ : Fin _) ≠ W.date := ne_of_lt hj
  simp [replace,hj',Function.update_of_ne he]

theorem successor_eq (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (x : ℝ) :
    W.successor s w x = C.update (C.after s w W.date.val)
      (Function.update (w W.date) W.store x) := by
  unfold successor cut
  rw [C.after_succ _ _ W.date.isLt,W.before]
  simp [replace]

theorem successor_mid (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (x y : ℝ) :
    W.successor s w ((x+y)/2) = (1/2:ℝ) • (W.successor s w x + W.successor s w y) := by
  simp only [W.successor_eq,C.update_mid]

theorem successor_dist (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (x y : ℝ) :
    ‖W.successor s w x - W.successor s w y‖ ≤ |x-y| := by
  rw [W.successor_eq,W.successor_eq]
  exact C.update_dist _ _ _ _ _

end WordData

end OWMR.Retail
