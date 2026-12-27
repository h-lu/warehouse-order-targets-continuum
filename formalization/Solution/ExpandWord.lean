module

public import Solution.WordBox

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

variable {x y : Fin n → R.Vec} {j : Fin n} {i : Fin R.n} {ε δ : ℝ}

theorem SingleChange.expand (E : R.SingleChange x y j i) (hx : R.InnerWord x) (hy : R.InnerWord y)
    (hd : 0 < δ) : ∃ l u, R.Sides l u ∧ l j i = x j i ∧ u j i = y j i ∧
      ∀ z ∈ Icc l u, ∀ k r, x k r - δ < z k r ∧ z k r < y k r + δ := by
  have hf (k r) : ∃ a b : ℝ, (0 < a ∧ a < b ∧ b < R.A r) ∧
      ((k,r) = (j,i) → a = x k r ∧ b = y k r) ∧ x k r - δ < a ∧ b < y k r + δ := by
    rcases eq_or_ne (k,r) (j,i) with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨x k r,y k r,⟨(hx k r).1,E.1,(hy k r).2⟩,fun _ => ⟨rfl,rfl⟩,
        sub_lt_self _ hd,lt_add_of_pos_right _ hd⟩
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt (hx k r).1 (sub_lt_self (x k r) hd))
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (hy k r).2 (lt_add_of_pos_right (y k r) hd))
    exact ⟨a,b,⟨(max_lt_iff.mp ha).1,ha'.trans ((E.le k r).trans_lt hb),(lt_min_iff.mp hb').1⟩,
      fun h => (he h).elim,(max_lt_iff.mp ha).2,(lt_min_iff.mp hb').2⟩
  choose l u h using hf
  refine ⟨l,u,fun k r => (h k r).1,((h j i).2.1 rfl).1,((h j i).2.1 rfl).2,fun z hz k r => ?_⟩
  exact ⟨(h k r).2.2.1.trans_le (hz.1 k r),(hz.2 k r).trans_lt (h k r).2.2.2⟩

theorem SingleChange.enlarge (E : R.SingleChange x y j i) (hx : R.InnerWord x) (hy : R.InnerWord y)
    (hx' : dist x w < ε) (hy' : dist y w < ε) (hd : 0 < δ) :
    ∃ l u, R.Sides l u ∧ ∀ z ∈ Icc l u, dist z w < ε ∧
      dist (setEntry z j i (l j i)) x < δ ∧ dist (setEntry z j i (u j i)) y < δ := by
  have he := dist_nonneg.trans_lt hx'
  let η := min δ (ε - max (dist x w) (dist y w))
  have hp : 0 < η := lt_min hd (sub_pos.mpr (max_lt hx' hy'))
  have hx'' : dist x w < ε - η/2 := by
    linarith [show η ≤ ε - max (dist x w) (dist y w) from min_le_right _ _,
      le_max_left (dist x w) (dist y w)]
  have hy'' : dist y w < ε - η/2 := by
    linarith [show η ≤ ε - max (dist x w) (dist y w) from min_le_right _ _,
      le_max_right (dist x w) (dist y w)]
  obtain ⟨l,u,hlu,hl,hu,h⟩ := E.expand hx hy (half_pos hp)
  refine ⟨l,u,hlu,fun z hz => ⟨?_,?_⟩⟩
  · apply (dist_pi_lt_iff he).mpr
    intro k
    refine (dist_pi_lt_iff he).mpr fun r => ?_
    have h₁ := ((dist_le_pi_dist (x k) (w k) r).trans (dist_le_pi_dist x w k)).trans_lt hx''
    have h₂ := ((dist_le_pi_dist (y k) (w k) r).trans (dist_le_pi_dist y w k)).trans_lt hy''
    rw [Real.dist_eq,abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith [(h z hz k r).1,(h z hz k r).2]
  have hi : η ≤ δ := min_le_left _ _
  constructor <;> refine (dist_pi_lt_iff hd).mpr fun k => (dist_pi_lt_iff hd).mpr fun r => ?_ <;>
    rcases eq_or_ne (k,r) (j,i) with hq|hq
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    rwa [entry_self,hl,dist_self]
  · rw [entry_other z hq,Real.dist_eq,abs_lt]
    constructor <;> linarith [(h z hz k r).1,(h z hz k r).2,E.2 k r hq]
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    rwa [entry_self,hu,dist_self]
  · rw [entry_other z hq,Real.dist_eq,abs_lt]
    constructor <;> linarith [(h z hz k r).1,(h z hz k r).2,E.2 k r hq]

end OWMR.Retail
