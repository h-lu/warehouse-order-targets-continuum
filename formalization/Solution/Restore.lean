module

public import Solution.PipelineError

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

def cuts (R : Retail) {L : ℕ+} (X : ℕ → R.Pair L) (e : ℕ → ℝ) (j : ℕ) : R.Vec :=
  takeUp ((X j).1.1 - (X j).2.1) (max (arriving L e j - R.residual (X j)) 0)

def restore (R : Retail) {L : ℕ+} (X : ℕ → R.Pair L) (e : ℕ → ℝ) :=
  R.altered X e (R.cuts X e)

def Deferrable (R : Retail) {L : ℕ+} (X : ℕ → R.Pair L) (e : ℕ → ℝ) :=
  ∀ j, e j ∈ Icc 0 (R.quantity (X j))

namespace ReducedRun
variable (H : R.ReducedRun X D)
include H

theorem cuts_range (e : ℕ → ℝ) (j : ℕ) :
    R.cuts X e j ∈ Icc 0 ((X j).1.1 - (X j).2.1) :=
  takeUp_range (sub_nonneg.mpr (H.allowed j).1.2) _

theorem cuts_total (he : R.Deferrable X e) (j : ℕ) :
    (∑ i, R.cuts X e j i) = max (arriving L e j - R.residual (X j)) 0 := by
  have hh : arriving L e j ≤ R.onHand (X j).1 := by
    rcases le_or_gt (L:ℕ) j with ht|ht
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' ht
      rw [arriving_receipt,H.received]
      exact (he t).2.trans (le_add_of_nonneg_left (H.res_nonneg _))
    rw [arriving_early ht]
    exact sub_nonneg.mpr (H.reduced j).1.1
  have hv : 0 ≤ (X j).1.1 - (X j).2.1 := sub_nonneg.mpr (H.allowed j).1.2
  apply takeUp_sum hv (le_max_right _ _)
  apply max_le _ (Finset.sum_nonneg fun i _ => hv i)
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,residual]
  unfold onHand at hh
  linarith

theorem cuts_none (hz : arriving L e j = 0) : R.cuts X e j = 0 := by
  rw [cuts,hz,max_eq_right (sub_nonpos.mpr (H.res_nonneg _))]
  exact takeUp_zero (sub_nonneg.mpr (H.allowed j).1.2)

theorem restore_allowed (he : R.Deferrable X e) (j : ℕ) :
    R.Allowed (R.restore X e j).1 (R.restore X e j).2 := by
  have hv := H.cuts_range e j
  have hp : 0 ≤ previous (R.cuts X e) j := by
    cases j with
    | zero => simp
    | succ j => rw [previous_succ]; exact (H.cuts_range _ _).1
  have hh : 0 ≤ previous e j := by
    cases j with
    | zero => simp
    | succ j => rw [previous_succ]; exact (he _).1
  refine ⟨⟨⟨?_,?_⟩,?_⟩,add_nonneg (H.allowed j).2 hv.1⟩
  · unfold restore
    rw [R.altered_front]
    simp only [altered,Pi.add_apply,Finset.sum_add_distrib,H.cuts_total he]
    unfold residual
    linarith [le_max_left (arriving L e j - ((∑ i, (X j).2.1 i) - R.front (X j).1)) 0]
  · apply sub_nonneg.mp
    exact show 0 ≤ R.quantity (R.restore X e j) from by
      rw [restore,R.altered_order]
      exact add_nonneg (sub_nonneg.mpr (he j).2) hh
  · have hx := le_sub_iff_add_le.mp hv.2
    rw [add_comm] at hx
    exact hx.trans (le_add_of_nonneg_right hp)

theorem restore_run (hd : ∀ j, D j ∈ R.box) (he : R.Deferrable X e) :
    R.ReducedRun (R.restore X e) D := by
  refine ⟨fun j => ?_,H.restore_allowed he,R.altered_step H.step _ _⟩
  induction j with
  | zero => rw [restore,R.altered_init]; exact H.reduced _
  | succ j ih =>
    rw [restore,R.altered_step H.step]
    exact R.next_reduced ih (H.restore_allowed he j) (hd j)

end ReducedRun
end OWMR.Retail
