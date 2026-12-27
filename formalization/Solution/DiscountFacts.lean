module

public import Solution.DiscountPolicy

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h β m : ℝ} {V : R.State L → ℝ}
  {s : R.State L} {a : R.Action}

namespace DiscountFacts

variable (H : R.DiscountFacts h β m V)
include H

theorem lower (hs : R.Reduced s) : m ≤ V s := H.2.2.2.1.1 ⟨s,hs,rfl⟩

theorem nonneg (hs : R.Reduced s) : 0 ≤ V s := (H.2.2.2.2.2.1 _ hs).2.1

theorem mono (hs : R.Reduced s) {t} (ht : R.Reduced t) (hb : s.2 = t.2) (hr : s.1 ≤ t.1) :
    V t ≤ V s := (H.2.2.2.2.2.1 _ hs).1 t ht hb hr

theorem test : R.TestValue V :=
  ⟨measurable_patch (R.closed_reduced L) H.2.1,fun _ hs => H.nonneg hs,
    fun _ hs _ ha => ((H.2.2.2.2.2.1 _ hs).2.2.2 _ ha).1⟩

theorem le (hs : R.Reduced s) (ha : R.Allowed s a) : V s ≤ R.dp h β V s a :=
  ((H.2.2.2.2.2.1 _ hs).2.2.2 _ ha).2

theorem eq (hs : R.Reduced s) : ∃ a, R.CompactChoice s a ∧ V s = R.dp h β V s a := by
  obtain ⟨f,_,he⟩ := H.2.2.2.2.2.2
  exact ⟨f s,(he s hs).1,(he s hs).2.1⟩

theorem stage : R.Stage h β V V := by
  refine ⟨H.test.int,fun _ hs _ ha => H.le hs ha,fun _ hs => ?_⟩
  obtain ⟨a,ha,he⟩ := H.eq hs
  exact ⟨a,ha.1,he⟩

theorem floor (hh : h ∈ R.rates) (hβ : 0 < β) (hs : R.Reduced s)
    (ha : R.Allowed s a) (he : V s = R.dp h β V s a) : R.floorP s ≤ a.2 := by
  have h0 : R.Stage h β (fun s => 0 + V s) V := by simpa using H.stage
  exact h0.strict_floor hh hβ hs ha (by simpa using he)

theorem unique (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) :
    V s = R.infiniteValue h β s := by
  apply (ENNReal.ofReal_eq_ofReal_iff (H.nonneg hs) (R.infinite_nonneg hh hβ hs)).mp
  exact (H.2.2.2.2.2.1 _ hs).2.2.1.symm.trans (R.discount_equality hh hβ hs)

theorem bound (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) {B} (hb : ‖s‖ ≤ B) :
    V s ≤ R.linearBound h β B := (H.unique hh hβ hs).le.trans (R.infinite_bound hh hβ hs hb)

theorem cost_le (hβ : 0 ≤ β) (hs : R.Reduced s) (ha : R.Allowed s a)
    (he : V s = R.dp h β V s a) :
    R.cost h s a ≤ V s - m + (1-β)*m := by
  have hl := le_mean (H.test.int _ hs _ ha) (R.day_ae.mono fun D hd =>
    H.lower (R.next_reduced hs ha hd))
  unfold dp at he
  linarith [mul_le_mul_of_nonneg_left hl hβ]

end DiscountFacts
end OWMR.Retail
