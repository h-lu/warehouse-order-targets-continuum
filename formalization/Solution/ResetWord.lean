module

public import Solution.Walk

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {D : ℕ → R.Vec}
  {n k : ℕ} {h : ℝ} {C : R.Control L}

namespace ResetData

variable (H : R.ResetData h C)
include H

theorem rise (hd : ∀ j < n, D j ∈ C.U) (hs : s ∈ C.bandSet) :
    C.walk s D n ∈ C.bandSet ∧
      min (-R.LA L + (n:ℝ)*(2*C.δ)) (R.edge L + 2*C.δ) ≤ R.back (C.walk s D n) := by
  induction n with
  | zero =>
    exact ⟨hs,(min_le_left _ _).trans (by simp only [Nat.cast_zero,zero_mul,add_zero]; exact hs.1.2.1)⟩
  | succ n ih =>
    obtain ⟨hn,hx⟩ := ih fun j hj => hd j (by omega)
    have ht := hd n (by omega)
    refine ⟨(H.falls hn ht).1,le_trans ?_ (H.increases hn ht)⟩
    rw [← min_add_add_right]
    refine le_min ?_ (min_le_right _ _)
    push_cast
    have he : -R.LA L + ((n:ℝ)+1)*(2*C.δ) = (-R.LA L + (n:ℝ)*(2*C.δ)) + 2*C.δ := by ring
    rw [he]
    have hz : R.edge L + 2*C.δ ≤ R.edge L + 2*C.δ + 2*C.δ := by linarith [H.actions.near.pos]
    exact (min_le_min le_rfl hz).trans (by rw [min_add_add_right]; exact add_le_add_left hx _)

theorem deep (hk : R.d + 2*C.δ ≤ (k:ℝ)*(2*C.δ)) (hkn : k ≤ n)
    (hd : ∀ j < n, D j ∈ C.U) (hs : s ∈ C.bandSet) : R.Deep C (C.walk s D n) := by
  have h₁ := H.actions.near.pos
  have hv := (H.rise hd hs).2
  have hl : R.edge L + 2*C.δ ≤ R.back (C.walk s D n) := by
    refine (le_min ?_ le_rfl).trans hv
    unfold edge LA
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hkn)
      (show 0 ≤ 2*C.δ by positivity)]
  cases n with
  | zero =>
    have hk0 := Nat.eq_zero_of_le_zero hkn
    rw [hk0,Nat.cast_zero,zero_mul] at hk
    linarith [R.d_pos]
  | succ n =>
    obtain ⟨hu,hp,hr⟩ := H.falls
      (H.rise (D := D) (n := n) (fun j hj => hd j (by omega)) hs).1 (hd n (by omega))
    exact ⟨hu,hp,hr,hl⟩

theorem reset (hk : R.d + 2*C.δ ≤ (k:ℝ)*(2*C.δ)) (hm : C.m = k+(L:ℕ)) :
    R.Reset C := by
  have hL := L.pos
  refine ⟨H.inside.pos,by omega,H.inside.side,H.low,H.high,H.inside.mass,
    fun _ hs _ hd => H.ships hs hd,?_⟩
  intro w hw
  let D := fun j => if hj : j < C.m then w ⟨j,hj⟩ else 0
  have hd (j) (hj : j < k+(L:ℕ)) : D j ∈ C.U := by
    rw [← hm] at hj
    simpa only [D,dite_eq_left hj] using hw ⟨j,hj⟩
  obtain ⟨t,ht⟩ := H.actions.near.nonempty
  have hx := H.deep hk (Nat.le_add_right _ (L:ℕ)) hd ht
  refine ⟨_,hx.1,H.buys hx,fun s hs => ?_⟩
  change C.walk s D C.m = _
  rw [hm]
  refine C.walk_forget D fun j hj => ?_
  obtain ⟨hj,hu⟩ := Finset.mem_Ico.mp hj
  have hg (i) (hi : i < j) := hd i (hi.trans hu)
  exact H.common (H.deep hk hj hg hs) (H.deep hk hj hg ht)

end ResetData
end OWMR.Retail
