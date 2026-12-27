module

public import Solution.ConstantLevel

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

variable (R)

theorem box_append {v : Fin m → R.Vec} (hw : w ∈ R.wordBox n)
    (hv : v ∈ R.wordBox m) : Fin.append w v ∈ R.wordBox (n+m) := by
  intro j
  by_cases hj : j.val < n
  · have he : j = Fin.castAdd m (⟨j.val,hj⟩ : Fin n) := rfl
    rw [he,Fin.append_left]
    exact hw _
  · let i : Fin m := ⟨j.val-n,by omega⟩
    have he : j = Fin.natAdd n i := Fin.ext (Nat.add_sub_of_le (not_lt.mp hj)).symm
    rw [he,Fin.append_right]
    exact hv _

theorem box_snoc (hw : w ∈ R.wordBox n) (hd : D ∈ R.box) :
    Fin.snoc (α := fun _ => R.Vec) w D ∈ R.wordBox (n+1) := by
  intro j
  induction j using Fin.lastCases with
  | cast i => rw [Fin.snoc_castSucc]; exact hw _
  | last => rw [Fin.snoc_last]; exact hd

theorem cont_snoc {X : Type*} [TopologicalSpace X]
    {g : X → Fin n → R.Vec} {f : X → R.Vec} (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun x => Fin.snoc (α := fun _ => R.Vec) (g x) (f x)) := by
  apply continuous_pi
  intro j
  induction j using Fin.lastCases with
  | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply _).comp hg
  | last => simp only [Fin.snoc_last]; exact hf

namespace Control
variable {R} (C)

theorem after_agree {v : Fin m → R.Vec} (s : R.State L) (hk : k ≤ n) (hl : k ≤ m)
    (he : ∀ j : Fin k, w (j.castLE hk) = v (j.castLE hl)) :
    C.after s w k = C.after s v k := by
  refine C.walk_agree (fun i hi => ?_) rfl
  simp only [dite_eq_left (hi.trans_le hk),dite_eq_left (hi.trans_le hl)]
  exact he ⟨i,hi⟩

theorem after_take (s : R.State L) (w : Fin n → R.Vec) (hk : k ≤ n) :
    C.after s w k = C.after s (fun j : Fin k => w (j.castLE hk)) k :=
  C.after_agree s hk le_rfl fun _ => rfl

theorem after_append_first (s : R.State L) (w : Fin n → R.Vec) (v : Fin m → R.Vec) :
    C.after s (Fin.append w v) n = C.after s w n :=
  C.after_agree s (Nat.le_add_right n m) le_rfl (fun j => Fin.append_left w v j)

theorem after_append (s : R.State L) (w : Fin n → R.Vec) (v : Fin m → R.Vec) :
    C.after s (Fin.append w v) (n+m) = C.after (C.after s w n) v m := by
  unfold after
  rw [C.walk_add]
  refine C.walk_agree (fun j hj => ?_) (C.after_append_first _ _ _)
  simp only [dite_eq_left (Nat.add_lt_add_left hj n),dite_eq_left hj]
  exact Fin.append_right w v ⟨j,hj⟩

theorem after_snoc (s : R.State L) (w : Fin n → R.Vec) (D : R.Vec) :
    C.after s (Fin.snoc (α := fun _ => R.Vec) w D) (n+1) = C.update (C.after s w n) D := by
  rw [C.after_succ _ _ (Nat.lt_succ_self _),
    C.after_agree (v := w) s (Nat.le_succ _) le_rfl (fun j => Fin.snoc_castSucc (α := fun _ => R.Vec) D w j)]
  exact congrArg (C.update _) (Fin.snoc_last (α := fun _ => R.Vec) D w)

theorem after_same (w : Fin n → R.Vec) (he : C.after s w k = C.after t w k) (hk : k ≤ m) :
    C.after s w m = C.after t w m := C.walk_same _ he hk

theorem walk_word (s : R.State L) (D : ℕ → R.Vec) (n : ℕ) :
    C.walk s D n = C.after s (fun j : Fin n => D j.val) n :=
  C.walk_agree (fun j hj => by simp [hj]) rfl

end Control
end OWMR.Retail
