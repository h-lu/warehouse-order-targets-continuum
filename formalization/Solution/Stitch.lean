module

public import Solution.Successor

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

def stitch (R : Retail) (n : ℕ) {t : ℕ} (p : (Fin t → R.Vec) × (ℕ → R.Vec)) :
    Fin n → R.Vec := fun j => if h : j.val < t then p.1 ⟨j.val,h⟩ else p.2 (j.val - t)

@[fun_prop] theorem measurable_stitch (R : Retail) (n t : ℕ) :
    Measurable (R.stitch n (t := t)) := by
  apply Measurable.of_eval
  intro j
  unfold stitch
  split <;> fun_prop

theorem stitch_law (R : Retail) (n t : ℕ) :
    MeasurePreserving (R.stitch n) ((R.words t).prod R.stream) (R.words n) := by
  have hs : MeasurePreserving (fun D : ℕ → R.Vec =>
      ((fun i : Fin t => D i.val),fun j => D (t+j))) R.stream ((R.words t).prod R.stream) :=
    split_iid R.day t
  refine ⟨R.measurable_stitch n t,?_⟩
  rw [← hs.map_eq,Measure.map_map (R.measurable_stitch n t) hs.measurable]
  have he : R.stitch n ∘ (fun D : ℕ → R.Vec =>
      ((fun i : Fin t => D i.val),fun j => D (t+j))) =
      fun D j => D j.val := by
    funext D j
    simp only [Function.comp_apply,stitch]
    split
    · rfl
    · rename_i h
      rw [Nat.add_sub_of_le (le_of_not_gt h)]
  rw [he]
  exact R.stream_words Fin.val_injective

namespace WordData
variable (W)

def prefixOf (w : Fin (C.m+W.k) → R.Vec) : Fin W.cut → R.Vec :=
  fun j => w (Fin.castLE W.cut_le j)

def extend (w : Fin (C.m+W.k) → R.Vec) (D : ℕ → R.Vec) :=
  R.stitch (C.m+W.k) (W.prefixOf w,D)

theorem prefix_stitch (p : Fin W.cut → R.Vec) (D : ℕ → R.Vec) :
    W.prefixOf (R.stitch (C.m+W.k) (p,D)) = p := by
  funext j
  simp [prefixOf,stitch]

theorem extend_early (w : Fin (C.m+W.k) → R.Vec) (D : ℕ → R.Vec)
    (i : Fin (C.m+W.k)) (hi : i.val < W.cut) : W.extend w D i = w i := by
  simp [extend,stitch,prefixOf,hi]

theorem prefix_eq (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (D : ℕ → R.Vec)
    (x : ℝ) : W.successor s (W.extend w D) x = W.successor s w x := by
  rw [W.successor_eq,W.successor_eq,W.extend_early _ _ _ (Nat.lt_succ_self _)]
  refine congrArg (fun u => C.update u _) (C.walk_agree ?_ rfl)
  intro j hj
  have hk := hj.trans W.date.isLt
  simp only [dite_eq_left hk]
  exact W.extend_early _ _ _ (hj.trans (Nat.lt_succ_self _))

theorem walk_end (s : R.State L) (w : Fin (C.m+W.k) → R.Vec) (D : ℕ → R.Vec)
    (x : ℝ) : C.after s (W.replace (W.extend w D) x) (C.m+W.k) =
      C.walk (W.successor s w x) D W.remaining := by
  rw [← W.prefix_eq s w D x]
  generalize he : W.extend w D = v
  have h : ∀ i : Fin (C.m+W.k), W.cut ≤ i.val → W.replace v x i = D (i.val - W.cut) := by
    intro i hi
    have hne : i ≠ W.date := ne_of_gt hi
    rw [replace,Function.update_of_ne hne,← he,extend,stitch,dite_eq_right hi.not_gt]
  unfold successor Control.after
  conv_lhs => arg -1; rw [← W.count]
  rw [C.walk_add]
  apply C.walk_agree _ rfl
  intro j hj
  have hk : W.cut+j < C.m+W.k := (Nat.add_lt_add_left hj W.cut).trans_eq W.count
  simp only [dite_eq_left hk]
  exact (h _ (Nat.le_add_right _ _)).trans (by simp)

end WordData
end OWMR.Retail
