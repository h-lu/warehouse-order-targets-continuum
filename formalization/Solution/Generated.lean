module

public import Solution.PastTotals

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a r e : ℝ} {w : Tail L} {v D : R.Vec}

theorem generated_slot (w : Tail L) (a : ℝ) (v D : R.Vec) (i : Fin L) :
    (R.fixedNext a (fromPast a w) v D).2 i =
      a + totalFrom w i.val + ∑ k, D k := by
  simp only [fixedNext,nextState]
  split
  next hi => rw [show (⟨i.val + 1,hi⟩ : Fin L) = laterSlot (L := L) ⟨i.val,by omega⟩ from rfl,
    R.assemble_later]; rfl
  next hi => rw [totalFrom_end _ (by omega),add_zero]

theorem generated_front (w : Tail L) (a : ℝ) (v D : R.Vec) :
    R.front (R.fixedNext a (fromPast a w) v D) =
      a + (∑ k, w k) + ∑ k, D k := by rw [front,R.generated_slot,totalFrom_zero]

theorem generated_tail (w : Tail L) (a : ℝ) (v D : R.Vec) :
    R.tail (R.fixedNext a (fromPast a w) v D) = fromPast a (renew w (∑ k, D k)) := by
  funext i
  change (R.fixedNext _ _ _ _).2 (laterSlot (L := L) i) = _
  rw [R.generated_slot,later_val,fromPast_eq,totalFrom_renew _ _ i.isLt,add_assoc]

theorem high_generated (L : ℕ+) (a : ℝ) : R.highTail L a ∈ R.generated L a :=
  ⟨_,fun _ => ⟨R.total_pos.le,le_rfl⟩,rfl⟩

theorem sum_past (hw : w ∈ R.past L) : (∑ k, w k) ≤ R.LA L - R.total := by
  have hb := totalFrom_le (x := R.total) (fun i => (hw i).2) 0
  rw [totalFrom_zero,Nat.sub_zero,Nat.cast_sub L.pos,Nat.cast_one,sub_mul,one_mul] at hb
  exact hb

theorem high_front (L : ℕ+) (a : ℝ) (v D : R.Vec) :
    R.front (R.fixedNext a (R.highTail L a) v D) =
      a + (R.LA L - R.total) + ∑ k, D k := by
  rw [highTail,R.generated_front,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub L.pos,Nat.cast_one,sub_mul,one_mul,LA]

theorem generated_in (ha : a ≤ 0) (hw : w ∈ R.past L) (hv : 0 ≤ v) (hd : D ∈ R.box)
    (hb : R.front (R.fixedNext a (fromPast a w) v D) ≤ ∑ i, D i) :
    R.fixedNext a (fromPast a w) v D ∈ R.fixedSet L a := by
  have hn := R.sum_nonneg hd.1
  have h₀ := fun i => (hw i).1
  have h₁ := fun i => (hw i).2
  refine ⟨⟨⟨hb.trans ?_,fun i j hij => ?_⟩,add_nonneg hv hd.1⟩,?_,fun i => ?_⟩
  · exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hv i)
  · rw [R.generated_slot,R.generated_slot]
    exact add_le_add_left (add_le_add_right (totalFrom_anti h₀ hij) _) _
  · rw [back,R.generated_slot]
    exact (le_add_of_nonneg_right (totalFrom_nonneg h₀ _)).trans (le_add_of_nonneg_right hn)
  · rw [R.generated_slot]
    have hl : i.val ≤ (L:ℕ)-1 := by omega
    have hi := totalFrom_le h₁ i.val
    rw [Nat.cast_sub hl,Nat.cast_sub L.pos,Nat.cast_one] at hi
    linarith [R.sum_le_total hd]

theorem demand_loss (hd : D ∈ R.box) (i : Fin R.n) :
    R.A i - D i ≤ R.total - ∑ j, D j := by
  rw [total,← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun i => R.A i - D i)
    (fun j _ => sub_nonneg.mpr (hd.2 j)) (Finset.mem_univ i)

end OWMR.Retail
