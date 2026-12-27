module

public import Solution.Extrema

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a : R.Action} {P B : ℝ}
  {F : ℕ → R.State L → ℝ} {T : Set (R.State L)}

def Peak (s : R.State L) : Prop :=
  R.A ≤ s.1 ∧ ∀ j, s.2 j = R.d - (j.val:ℝ) * R.total

theorem peak_band (hs : s ∈ R.compactStates L P B) (hm : R.Peak s) :
    s ∈ R.band L P B 0 := by
  have hf : R.front s = R.d := by simpa [front] using hm.2 ⟨0,L.pos⟩
  exact ⟨hs,fun j => by rw [add_zero,hm.2 j],fun i => by
    rw [hf,sub_zero]; exact (R.d_le i).trans (hm.1 i)⟩

theorem endpoint_rise (hs : s ∈ R.compactStates L P B)
    (ha : R.Allowed s a) (hp : a.2 = R.boundaryP s) :
    R.A ≤ (R.nextState s a R.A).1 ∧ R.edge L < R.back (R.nextState s a R.A) := by
  refine ⟨le_add_of_nonneg_left ha.2,?_⟩
  rw [R.next_back,hp,boundaryP]
  change R.edge L < min _ _ + R.total
  rw [← sub_lt_iff_lt_add]
  apply lt_min
  · have h := hs.2.1
    unfold LA at h
    unfold edge
    linarith [R.d_lt_total]
  · exact sub_lt_self _ R.total_pos

/-- Repeating the endpoint vector sets the last coordinate above the boundary
after the first step. A further L steps erase every warehouse coordinate. -/
theorem reaches_peak (hne : T.Nonempty) (ht : T ⊆ R.compactStates L P B)
    (he : ∀ s ∈ T, ∃ a, R.Allowed s a ∧ a.2 = R.boundaryP s ∧ R.nextState s a R.A ∈ T) :
    ∃ s ∈ T, R.Peak s := by
  have hx (n : ℕ) : ∃ s ∈ T, (R.A ≤ s.1 ∧ R.edge L < R.back s) ∧
      ∀ j : Fin L, (L:ℕ) ≤ j.val+n → s.2 j = R.d - (j.val:ℝ) * R.total := by
    induction n with
    | zero =>
      obtain ⟨s,hs⟩ := hne
      obtain ⟨a,ha,hp,hm⟩ := he s hs
      exact ⟨_,hm,R.endpoint_rise (ht hs) ha hp,fun j hj => by omega⟩
    | succ n ih =>
      obtain ⟨s,hs,hh,hx⟩ := ih
      obtain ⟨a,ha,hp,hm⟩ := he s hs
      refine ⟨_,hm,R.endpoint_rise (ht hs) ha hp,fun j hj => ?_⟩
      change (if hk : j.val+1 < (L:ℕ) then s.2 ⟨j.val+1,hk⟩ else a.2) + R.total = _
      by_cases hk : j.val+1 < (L:ℕ)
      · rw [dite_eq_left hk,hx ⟨_,hk⟩ (by simp; omega)]
        simp only [Nat.cast_add,Nat.cast_one]
        ring
      · rw [dite_eq_right hk,hp,boundaryP,min_eq_right hh.2.le,edge,
          show ((L:ℕ):ℝ) = (j.val:ℝ)+1 by exact_mod_cast (show (L:ℕ) = j.val+1 by omega)]
        ring
  obtain ⟨s,hs,ha,hp⟩ := hx L
  exact ⟨s,hs,ha.1,fun j => hp j (Nat.le_add_left _ _)⟩

theorem peak_merge {a b : R.Action} (hs : R.Peak s) (ht : R.Peak t)
    (hp : a.2 = R.boundaryP s) (hq : b.2 = R.boundaryP t)
    {h : ℝ} (ha : a.1 = R.staticSplit h (R.front s)) (hb : b.1 = R.staticSplit h (R.front t)) :
    R.nextState s a R.A = R.nextState t b R.A := by
  have he : s.2 = t.2 := funext fun i => (hs.2 i).trans (ht.2 i).symm
  simp only [nextState,ha,hb,hp,hq,boundaryP,front,back,he]

end OWMR.Retail
