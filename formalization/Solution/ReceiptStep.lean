module

public import Solution.Additional

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a : R.Action}
    {h p : ℝ} {F : ℕ → R.State L → ℝ} {n : ℕ}

/-- The finite problem ends strictly before the first possible receipt. -/
def DispatchMin (R : Retail) {L : ℕ+} (h : ℝ) (F : ℕ → R.State L → ℝ)
    (s : R.State L) (a : R.Action) :=
  R.Allowed s a ∧ F L s = R.objective h (F ((L:ℕ)-1)) s a

namespace FiniteValues

theorem dispatch_le (H : R.FiniteValues h 1 F) (hs : R.Reduced s) (ha : R.Allowed s a) :
    F L s ≤ R.objective h (F ((L:ℕ)-1)) s a := by
  simpa only [Nat.sub_add_cancel L.pos] using H.le ((L:ℕ)-1) hs ha

theorem dispatch_exists (H : R.FiniteValues h 1 F) (hs : R.Reduced s) (hp : p ≤ R.back s) :
    ∃ a, R.DispatchMin h F s a ∧ a.2 = p := by
  obtain ⟨a,ha,he,hv⟩ := H.choose_p (Nat.sub_lt L.pos Nat.one_pos) hs hp
  rw [Nat.sub_add_cancel L.pos] at hv
  exact ⟨a,⟨ha,hv⟩,he⟩

theorem at_receipt (H : R.FiniteValues h 1 F) (hh : h ∈ R.rates)
    (hs : R.Reduced s) (ha : R.Allowed s a) :
    F L s + R.receipt L h a.2 ≤ R.objective h (F L) s a ∧
    (a.2 ≤ R.edge L → (F L s + R.receipt L h a.2 = R.objective h (F L) s a ↔
      R.DispatchMin h F s a)) := by
  have he := H.extra_step hh hs ha (n := (L:ℕ)-1) (b := a.2) (fun D hd => by
    rw [← R.next_back]
    exact H.additional hh (Nat.sub_lt L.pos Nat.one_pos) (R.next_reduced hs ha hd))
  rw [Nat.sub_add_cancel L.pos] at he
  refine ⟨by linarith [he.1,H.dispatch_le hs ha],fun hp => ?_⟩
  have he := he.2 hp
  exact ⟨fun he' => ⟨ha,by linarith⟩,fun hd => by linarith [hd.2]⟩

end FiniteValues

theorem boundaryP_bounds (R : Retail) (s : R.State L) :
    R.floorP s ≤ R.boundaryP s ∧ R.boundaryP s ≤ R.back s ∧ R.boundaryP s ≤ R.edge L := by
  refine ⟨min_le_min le_rfl ?_,min_le_left _ _,min_le_right _ _⟩
  unfold edge
  rw [neg_mul]
  linarith [R.d_pos]

theorem Interior.boundary_cont (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) :
    ContinuousOn (R.boundaryValue F) {s | R.Reduced s} :=
  (hf L).1.add (H.wait_cont.comp R.cont_back).continuousOn

theorem Interior.boundary_obj (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) (hs : R.Reduced s) (ha : R.Allowed s a) :
    R.objective (R.threshold L) (R.boundaryValue F) s a =
      R.objective (R.threshold L) (F L) s a +
      ∫ D, R.waitCost L (a.2 + ∑ i, D i) ∂R.day := by
  simp only [objective,boundaryValue,R.next_back]
  rw [integral_add (hf.int _ hs ha) (H.wait_integral _),add_assoc]

theorem Interior.boundary_spec (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) (hs : R.Reduced s) (ha : R.Allowed s a) :
    let h := R.threshold L
    let c := R.receipt L h (R.edge L)
    let V := R.boundaryValue F
    c + V s ≤ R.objective h V s a ∧
    (R.Optimal h c V s a ↔ a.2 = R.boundaryP s ∧ R.DispatchMin h F s a) := by
  have h₁ := hf.at_receipt H.rate hs ha
  have h₂ := H.wait_compare ha.1.1.2
  have h₃ := H.boundary_obj hf hs ha
  dsimp only at h₂ ⊢
  unfold Optimal
  rw [h₃]
  simp only [boundaryValue,boundaryP]
  refine ⟨by linarith [h₁.1,h₂.1],⟨fun he => ?_,fun he => ⟨ha,?_⟩⟩⟩
  · have hp := h₂.2.mp (by linarith [he.2,h₁.1,h₂.1])
    exact ⟨hp,(h₁.2 (hp.trans_le (min_le_right _ _))).mp (by linarith [he.2,h₂.2.mpr hp])⟩
  · have h := (h₁.2 (he.1.trans_le (min_le_right _ _))).mpr he.2
    linarith [h₂.2.mpr he.1]

end OWMR.Retail
