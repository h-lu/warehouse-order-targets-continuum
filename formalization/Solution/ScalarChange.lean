module

public import Solution.InsideWord

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

def SingleChange (R : Retail) {n : ℕ} (x y : Fin n → R.Vec) (j : Fin n) (i : Fin R.n) : Prop :=
  x j i < y j i ∧ ∀ k r, (k,r) ≠ (j,i) → x k r = y k r

variable {x y : Fin n → R.Vec} {j : Fin n} {i : Fin R.n}

theorem SingleChange.le (E : R.SingleChange x y j i) : x ≤ y := by
  intro k r
  rcases eq_or_ne (k,r) (j,i) with he|he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact E.1.le
  exact (E.2 k r he).le

theorem SingleChange.append (E : R.SingleChange x y j i) (v : Fin m → R.Vec) :
    R.SingleChange (Fin.append v x) (Fin.append v y) (Fin.natAdd m j) i := by
  refine ⟨by rw [Fin.append_right,Fin.append_right]; exact E.1,?_⟩
  intro k r h
  by_cases hk : k.val < m
  · rw [show k = Fin.castAdd n (⟨k.val,hk⟩ : Fin m) from rfl,Fin.append_left,Fin.append_left]
  · let z : Fin n := ⟨k.val-m,by omega⟩
    have he : k = Fin.natAdd m z := Fin.ext (Nat.add_sub_of_le (not_lt.mp hk)).symm
    rw [he,Fin.append_right,Fin.append_right]
    exact E.2 _ _ (fun hh => h (by rw [he,(Prod.mk.inj hh).1,(Prod.mk.inj hh).2]))

theorem one_change {f : (Fin n → R.Vec) → ℝ} (hn : f x ≠ f y) :
    ∃ u v j i, R.SingleChange u v j i ∧ f u ≠ f v ∧
      (∀ k r, u k r = x k r ∨ u k r = y k r) ∧ (∀ k r, v k r = x k r ∨ v k r = y k r) := by
  let B := Fin n × Fin R.n
  let z := fun S : Finset B => fun k r => if (k,r) ∈ S then y k r else x k r
  have hz (S : Finset B) (k r) : z S k r = x k r ∨ z S k r = y k r := by
    unfold z; split <;> simp
  have hd : ∃ (S : Finset B) (b : B), f (z S) ≠ f (z (insert b S)) := by
    by_contra! he
    have ha (S : Finset B) : f (z S) = f x := by
      induction S using Finset.induction_on with
      | empty => simp [z]
      | insert b S _ ih => exact (he S b).symm.trans ih
    exact hn (by simpa [z] using (ha Finset.univ).symm)
  obtain ⟨S,⟨j,i⟩,he⟩ := hd
  have hs (k r) (hh : (k,r) ≠ (j,i)) : z S k r = z (insert (j,i) S) k r := by
    simp [z,hh]
  rcases lt_trichotomy (z S j i) (z (insert (j,i) S) j i) with h|h|h
  · exact ⟨_,_,j,i,⟨h,hs⟩,he,hz _,hz _⟩
  · apply (he _).elim
    congr 1
    funext k r
    rcases eq_or_ne (k,r) (j,i) with hh|hh
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh; exact h
    exact hs k r hh
  · exact ⟨_,_,j,i,⟨h,fun k r hh => (hs k r hh).symm⟩,he.symm,hz _,hz _⟩

theorem one_near_change {f : (Fin n → R.Vec) → ℝ} (hw : w ∈ R.wordBox n)
    (hf : ContinuousOn f (R.wordBox n))
    (hl : ¬∀ᶠ x in 𝓝[R.wordBox n] w, f x = f w) {ε : ℝ} (he : 0 < ε) :
    ∃ x y j i, R.SingleChange x y j i ∧ f x ≠ f y ∧ R.InnerWord x ∧ R.InnerWord y ∧
      dist x w < ε ∧ dist y w < ε := by
  obtain ⟨u,v,hu,hv,hu',hv',hn⟩ := inner_difference hw hf hl he
  obtain ⟨x,y,j,i,hxy,hf',hx,hy⟩ := one_change hn
  have h {z : Fin n → R.Vec} (hz : ∀ k r, z k r = u k r ∨ z k r = v k r) :
      R.InnerWord z ∧ dist z w < ε := by
    refine ⟨fun k r => ?_,(dist_pi_lt_iff he).mpr fun k => (dist_pi_lt_iff he).mpr fun r => ?_⟩
    · rcases hz k r with h|h <;> rw [h]
      · exact hu k r
      · exact hv k r
    rcases hz k r with h|h <;> rw [h]
    · exact (dist_pi_lt_iff he).mp ((dist_pi_lt_iff he).mp hu' _) _
    · exact (dist_pi_lt_iff he).mp ((dist_pi_lt_iff he).mp hv' _) _
  exact ⟨x,y,j,i,hxy,hf',(h hx).1,(h hy).1,(h hx).2,(h hy).2⟩

end OWMR.Retail
