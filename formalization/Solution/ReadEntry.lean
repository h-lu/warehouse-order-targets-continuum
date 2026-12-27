module

public import Solution.FiniteGrid

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {h : ℝ} {C : R.Control L} {J N T k t : ℕ}
  {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
  {F : R.State L → (ℕ → R.Vec) → R.Process L}

/-- State at date t-k, using the current stock when k is zero. -/
def pastStock (R : Retail) (k : ℕ) (H : R.StockHistory L t) : R.Stock L :=
  if hk : t-k < t then (H.2 ⟨t-k,hk⟩).1 else H.1

/-- Only the last k observations are needed. The remaining coordinates are immaterial. -/
def pastStream (R : Retail) (k : ℕ) (H : R.StockHistory L t) : ℕ → R.Vec :=
  fun j => if hj : t-k+j < t then (H.2 ⟨t-k+j,hj⟩).2.2 else 0

theorem measurable_pastStock (R : Retail) (L : ℕ+) (t k : ℕ) :
    Measurable (R.pastStock (L := L) (t := t) k) := by
  unfold pastStock
  split <;> fun_prop

theorem measurable_pastStream (R : Retail) (L : ℕ+) (t k : ℕ) :
    Measurable (R.pastStream (L := L) (t := t) k) := by
  apply Measurable.of_eval
  intro j
  unfold pastStream
  split <;> fun_prop

def actionAfter (R : Retail) (h : ℝ) (F : R.State L → (ℕ → R.Vec) → R.Process L)
    (k : ℕ) (H : R.StockHistory L t) : R.Action :=
  (F (R.project h (R.pastStock k H)) (R.pastStream k H) k).1.2

namespace AdaptedPath
variable (A : R.AdaptedPath F)
include A

theorem actionAfter_meas (h : ℝ) (t k : ℕ) :
    Measurable (R.actionAfter (t := t) h F k) :=
  ((A.meas k).comp (((R.cont_project h).measurable.comp (R.measurable_pastStock L t k)).prodMk
    (R.measurable_pastStream L t k))).snd

theorem actionAfter_eq (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) (ω : z.Ω × (ℕ → R.Vec))
    (T k : ℕ) :
    R.actionAfter h F k (history R.step ξ π ω (T+k)) =
      (F (R.transformed h ξ π ω T).1 (R.future z T ω) k).1.2 := by
  have hs : R.pastStock k (history R.step ξ π ω (T+k)) = (R.run ξ π ω T).1 := by
    unfold pastStock
    split
    · rw [R.history_past]
      simp only [Nat.add_sub_cancel]; rfl
    · have : k = 0 := by omega
      subst k; rfl
  have hd (j) (hj : j < k) :
      R.pastStream k (history R.step ξ π ω (T+k)) j = R.future z T ω j := by
    rw [pastStream,dite_eq_left (by omega),R.history_past]
    simp only [Nat.add_sub_cancel]; rfl
  rw [actionAfter,hs,A.agree k _ _ _ hd]
  rfl

end AdaptedPath

open scoped Classical

def sinceEntry (R : Retail) (h : ℝ) (k : ℕ) (H : R.StockHistory L t) : Prop :=
  R.begun h ((L:ℕ)+1+k) H ∧ ¬ R.begun h ((L:ℕ)+1+k+1) H

def resumeAction (R : Retail) (h : ℝ) (F : R.State L → (ℕ → R.Vec) → R.Process L)
    (H : R.StockHistory L t) : R.Action :=
  ∑ k ∈ Finset.range (t+1), if R.sinceEntry h k H then R.actionAfter h F k H else 0

theorem AdaptedPath.resume_meas (A : R.AdaptedPath F) (h : ℝ) (t : ℕ) :
    Measurable (R.resumeAction (t := t) h F) := by
  unfold resumeAction
  apply Finset.measurable_fun_sum
  intro k _
  exact Measurable.ite ((R.measurable_begun h _).inter (R.measurable_begun h _).compl)
    (A.actionAfter_meas h t k) measurable_const

theorem AdaptedPath.resume_eq (A : R.AdaptedPath F) (k : ℕ)
    (he : ∀ j i, R.begun h i (history R.step ξ π ω j) ↔ N+i ≤ j) (ht : T = N+(L:ℕ)+1) :
    R.resumeAction h F (history R.step ξ π ω (T+k)) =
      (F (R.transformed h ξ π ω T).1 (R.future z T ω) k).1.2 := by
  have hh (i : ℕ) : R.sinceEntry h i (history R.step ξ π ω (T+k)) ↔ i = k := by
    rw [sinceEntry,he,he]; omega
  rw [resumeAction,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))
    (fun i _ hi => ite_eq_right (mt (hh i).mp hi)),ite_eq_left ((hh k).mpr rfl)]
  exact A.actionAfter_eq _ _ _ _ _ _

end OWMR.Retail
