module

public import Solution.BoundSplit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a : R.Action} {D : R.Vec}
    {h P B δ : ℝ} {F : ℕ → R.State L → ℝ} {n : ℕ}

theorem band_iff :
    s ∈ R.band L P B δ ↔ s ∈ R.compactStates L P B ∧ R.Profile (R.d + δ) s ∧
      ∀ i, R.front s - δ ≤ s.1 i := by
  simp only [band,Profile,mem_ofPred_eq,sub_add_eq_add_sub]

theorem last_component (hd : D ∈ R.box) (i : Fin R.n) :
    R.d - R.total + ∑ j, D j ≤ D i := by
  have h : R.A i - D i ≤ R.total - ∑ j, D j := by
    simpa only [Pi.sub_apply,Finset.sum_sub_distrib,total] using
      R.coord_le_sum (sub_nonneg.mpr hd.2) i
  linarith [R.d_le i]

theorem band_shift (hb : R.Profile (R.d + δ) s) (hp : a.2 ≤ R.edge L + δ)
    (ha : 0 ≤ a.1) (hd : D ∈ R.box) :
    R.Profile (R.d + δ) (R.nextState s a D) ∧
      ∀ i, R.front (R.nextState s a D) - δ ≤ (R.nextState s a D).1 i := by
  have h : a.2 ≤ R.d + δ - R.LA L := by simpa only [LA,edge,sub_add_eq_add_sub] using hp
  refine ⟨R.profile_next hb h hd,fun i => ?_⟩
  have hf := R.shift_cap hb h D ⟨0,L.pos⟩
  simp only [Nat.cast_zero,zero_add,one_mul] at hf
  change (R.nextState s a D).2 ⟨0,L.pos⟩ - δ ≤ a.1 i + D i
  linarith [R.last_component hd i,show 0 ≤ a.1 i from ha i]

theorem band_next (hs : s ∈ R.band L P B δ) (hp : a.2 ≤ R.edge L + δ)
    (ha : 0 ≤ a.1) (hd : D ∈ R.box) (hx : R.nextState s a D ∈ R.compactStates L P B) :
    R.nextState s a D ∈ R.band L P B δ :=
  R.band_iff.mpr ⟨hx,R.band_shift (R.band_iff.mp hs).2.1 hp ha hd⟩

def Thin (s : R.State L) := R.Reduced s ∧ R.Profile R.d s ∧ ∀ i, R.front s ≤ s.1 i

theorem thin_of_zero (hs : s ∈ R.band L P B 0) : R.Thin s := by
  simpa only [Thin,add_zero,sub_zero] using
    And.intro hs.1.1 (R.band_iff.mp hs).2

theorem thin_next (hs : R.Thin s) (hp : a.2 ≤ R.edge L)
    (ha : R.Allowed s a) (hd : D ∈ R.box) : R.Thin (R.nextState s a D) := by
  refine ⟨R.next_reduced hs.1 ha hd,?_⟩
  simpa only [add_zero,sub_zero] using R.band_shift (δ := 0)
    (by simpa using hs.2.1) (by simpa using hp) ha.2 hd

theorem FiniteValues.thin_eq {R : Retail} {F : ℕ → R.State L → ℝ} {s t : R.State L}
    (H : R.FiniteValues h 1 F) (hh : h ∈ R.rates) (hn : n ≤ (L:ℕ))
    (hs : R.Thin s) (ht : R.Thin t) (hb : t.2 = s.2) : F n t = F n s := by
  induction n with
  | zero => rw [H.zero hs.1,H.zero ht.1]
  | succ n ih =>
    have h₁ := (H.additional hh hn hs.1).2 (hs.2.1 ⟨n,hn⟩) (by rintro rfl; exact hs.2.2)
    have h₂ := (H.additional hh hn ht.1).2 (ht.2.1 ⟨n,hn⟩) (by rintro rfl; exact ht.2.2)
    rw [hb,ih (by omega)] at h₂
    exact sub_left_inj.mp (h₂.trans h₁.symm)

end OWMR.Retail
