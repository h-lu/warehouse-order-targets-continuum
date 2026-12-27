module

public import Solution.ResetData

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {D E : ℕ → R.Vec}
  {n k : ℕ} {C : R.Control L}

namespace Control

variable (C)

@[simp] theorem after_zero (w : Fin n → R.Vec) (s : R.State L) : C.after s w 0 = s := rfl

theorem after_succ (w : Fin n → R.Vec) (s : R.State L) (hk : k < n) :
    C.after s w (k+1) = C.update (C.after s w k) (w ⟨k,hk⟩) := by
  simp only [after,walk,dite_eq_left hk]

theorem walk_agree (he : ∀ i < n, D i = E i) (hs : s = t) : C.walk s D n = C.walk t E n := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [walk,walk,he n (Nat.lt_succ_self _),ih fun i hi => he i (by omega)]

theorem walk_add (s : R.State L) (D : ℕ → R.Vec) (t n : ℕ) :
    C.walk s D (t+n) = C.walk (C.walk s D t) (fun j => D (t+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,walk,walk,ih]

theorem walk_block (s : R.State L) (D : ℕ → R.Vec) (t n : ℕ) :
    C.walk s D (t+n) = C.after (C.walk s D t) (fun j : Fin n => D (t+j.val)) n := by
  rw [C.walk_add]
  exact C.walk_agree (fun j hj => by simp [hj]) rfl

theorem walk_same (D : ℕ → R.Vec) (he : C.walk s D n = C.walk t D n) (hk : n ≤ k) :
    C.walk s D k = C.walk t D k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [C.walk_add,C.walk_add,he]

theorem walk_forget (D : ℕ → R.Vec)
    (he : ∀ j ∈ Finset.Ico k (k+(L:ℕ)), C.f (C.walk s D j) = C.f (C.walk t D j)) :
    C.walk s D (k+(L:ℕ)) = C.walk t D (k+(L:ℕ)) := by
  have hL := L.pos
  refine Prod.ext ?_ (funext fun j => ?_)
  · let a := k+(L:ℕ)-1
    have ha : a+1 = k+(L:ℕ) := by unfold a; omega
    have hb := he a (Finset.mem_Ico.mpr (by unfold a; omega))
    rw [← ha,walk,walk]
    simp only [update,nextState,hb]
  · let n := (L:ℕ)-j.val
    have hn : j.val+n = (L:ℕ) := by unfold n; omega
    have aux (s : R.State L) : (C.walk s D (k+(L:ℕ))).2 j =
        (C.f (C.walk s D (k+j.val))).2 +
          ∑ l ∈ Finset.range n, ∑ i, D (k+j.val+l) i := by
      have h := R.coord_shift (D := D) (u := fun t => (C.walk s D t,C.f (C.walk s D t)))
        (fun _ => rfl) (k+j.val) n j hn.le
      rw [dite_eq_right hn.not_lt,Nat.add_assoc,hn] at h
      exact h
    rw [aux,aux,he _ (Finset.mem_Ico.mpr (by omega))]

end Control
end OWMR.Retail
