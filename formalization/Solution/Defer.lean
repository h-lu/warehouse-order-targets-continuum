module

public import Solution.ShiftOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a : R.Action} {k : ℕ} {d h β : ℝ}
  {U V : R.State L → ℝ}

/-- One step of a Bellman recursion. The left side may include a constant gain. -/
structure Stage (h β : ℝ) (U V : R.State L → ℝ) : Prop where
  integrable : ∀ s, R.Reduced s → ∀ a, R.Allowed s a →
    Integrable (fun D => V (R.nextState s a D)) R.day
  le : ∀ s, R.Reduced s → ∀ a, R.Allowed s a → U s ≤ R.dp h β V s a
  eq : ∀ s, R.Reduced s → ∃ a, R.Allowed s a ∧ U s = R.dp h β V s a

theorem dp_compare {a b : R.Action} {W : R.State L → ℝ} {c m : ℝ}
    (hβ : 0 ≤ β)
    (hi : Integrable (fun D => V (R.nextState s a D)) R.day)
    (hj : Integrable (fun D => W (R.nextState t b D)) R.day)
    (hc : R.cost h s a + c ≤ R.cost h t b)
    (hw : ∀ D ∈ R.box, V (R.nextState s a D) + m ≤ W (R.nextState t b D)) :
    R.dp h β V s a + (c + β * m) ≤ R.dp h β W t b := by
  have he := integral_mono_ae (hi.add (integrable_const m)) hj
    (R.day_ae.mono fun D hD => hw D hD)
  simp only [Pi.add_apply] at he
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at he
  unfold dp
  linarith [mul_le_mul_of_nonneg_left he hβ]

theorem dp_defer (hs : R.Reduced s) (ha : R.Allowed s a) (hp : a.2 < R.floorP s)
    (hi : ∀ s, R.Reduced s → ∀ a, R.Allowed s a →
      Integrable (fun D => V (R.nextState s a D)) R.day)
    (hβ : 0 ≤ β) (h : ℝ) {m : ℝ}
    (hw : ∀ u v, R.Raised u v ((L:ℕ)-1) (R.floorP s - a.2) → V v + m ≤ V u) :
    R.dp h β V s (a.1,R.floorP s) + β*m ≤ R.dp h β V s a := by
  have he : R.Allowed s (a.1,R.floorP s) :=
    ⟨⟨⟨ha.1.1.1,min_le_left _ _⟩,ha.1.2⟩,ha.2⟩
  simpa only [zero_add] using R.dp_compare hβ (hi _ hs _ he) (hi _ hs _ ha)
    (c := 0) (h := h) (m := m) (by rw [add_zero]; exact le_rfl)
    (fun D hD => hw _ _ (R.raised_order hs ha hp hD))

namespace Stage
variable {R}

theorem first (H : R.Stage h β U V) (hr : R.Raised s t 0 d) :
    U t + h*d ≤ U s := by
  obtain ⟨a,ha,he⟩ := H.eq s hr.left
  rw [he]
  apply (add_le_add_left (H.le t hr.right a (hr.allowed ha)) _).trans
  simp only [dp,cost,allocationCost,hr.front,↓reduceIte,hr.same]; linarith

theorem later (H : R.Stage h β U V) (hβ : 0 ≤ β) (hr : R.Raised s t (k+1) d)
    {m : ℝ} (hw : ∀ u v, R.Raised u v k d → V v + m ≤ V u) :
    U t + β*m ≤ U s := by
  obtain ⟨a,ha,he⟩ := H.eq s hr.left
  rw [he]
  apply (add_le_add_left (H.le t hr.right a (hr.allowed ha)) _).trans
  simpa only [zero_add] using R.dp_compare hβ (H.integrable _ hr.right _ (hr.allowed ha))
    (H.integrable _ hr.left _ ha) (c := 0) (h := h) (m := m)
    (by simp [cost,hr.front]) (fun D hD => hw _ _ (hr.step ha hD))

theorem strict_floor {c : ℝ} (H : R.Stage h β (fun s => c + V s) V)
    (hh : h ∈ R.rates) (hβ : 0 < β) (hs : R.Reduced s) (ha : R.Allowed s a)
    (he : c + V s = R.dp h β V s a) : R.floorP s ≤ a.2 := by
  by_contra! hp
  let d := R.floorP s - a.2
  have hp' : 0 < d := sub_pos.mpr hp
  have hw (k : ℕ) (u v : R.State L) (hr : R.Raised u v k d) :
      V v + β^k*(h*d) ≤ V u := by
    induction k generalizing u v with
    | zero => simpa [add_assoc] using H.first hr
    | succ k ih =>
      simpa only [add_assoc,add_le_add_iff_left,pow_succ',mul_assoc]
        using H.later hβ.le hr ih
  have hc : R.Allowed s (a.1,R.floorP s) :=
    ⟨⟨⟨ha.1.1.1,min_le_left _ _⟩,ha.1.2⟩,ha.2⟩
  exact (not_lt_of_ge (H.le _ hs _ hc))
    ((lt_add_of_pos_right _ (mul_pos hβ (mul_pos (pow_pos hβ _) (mul_pos hh.1 hp')))).trans_le
      ((R.dp_defer hs ha hp H.integrable hβ.le h (hw _)).trans_eq he.symm))

end Stage
end OWMR.Retail
