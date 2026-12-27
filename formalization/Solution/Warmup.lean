module

public import Solution.Attains

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped Classical
variable (R : Retail) {L : ℕ+} {z : Seed} {t : ℕ} {h : ℝ} {f : R.State L → R.Action}

abbrev StockHistory (L : ℕ+) (t : ℕ) := History (R.Stock L) R.Flow R.Vec t

def starting (H : R.StockHistory L t) : R.Stock L :=
  if ht : 0 < t then (H.2 ⟨0,ht⟩).1 else H.1

def elapsed (k : ℕ) (H : R.StockHistory L t) : R.Vec :=
  ∑ i : Fin (t-k), (H.2 (i.castLE (Nat.sub_le _ _))).2.2

def waitLength (L : ℕ+) := max (L:ℕ) R.longest

def begun (h : ℝ) (k : ℕ) (H : R.StockHistory L t) : Prop :=
  k ≤ t ∧ R.waitLength L ≤ t-k ∧ ∀ i, ‖R.project h (R.starting H)‖ ≤ R.elapsed k H i

@[fun_prop] theorem measurable_starting : Measurable (R.starting (L := L) (t := t)) := by
  unfold starting
  by_cases ht : 0 < t <;> simp only [ht,↓reduceDIte] <;> fun_prop

@[fun_prop] theorem measurable_elapsed (k : ℕ) :
    Measurable (R.elapsed (L := L) (t := t) k) := by unfold elapsed; fun_prop

theorem measurable_begun (h : ℝ) (k : ℕ) :
    MeasurableSet {H : R.StockHistory L t | R.begun h k H} := by
  unfold begun
  simp only [ofPred_and,ofPred_forall]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun i => measurableSet_le
      (((R.cont_project h).measurable.comp R.measurable_starting).norm)
      ((measurable_pi_apply i).comp (R.measurable_elapsed _))))

theorem begun_history (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z)
    (ω : z.Ω × (ℕ → R.Vec)) (t k : ℕ) :
    R.begun h k (history R.step ξ π ω t) ↔ k ≤ t ∧
      ω ∈ R.filled z ‖R.project h ξ‖ (R.waitLength L) (t-k) := by
  have hs : R.starting (history R.step ξ π ω t) = ξ := by
    unfold starting
    split
    · rw [R.history_past]; rfl
    · have : t = 0 := by omega
      subst t; rfl
  have he : R.elapsed k (history R.step ξ π ω t) = R.cumulative ω.2 (t-k) := by
    simp only [elapsed,R.history_past,Fin.val_castLE,cumulative]
    exact Fin.sum_univ_eq_sum_range _ _
  rw [begun,hs,he]; rfl

def prep (h : ℝ) (f : R.State L → R.Action) (H : R.StockHistory L t) : R.Action :=
  let s := R.project h H.1
  if R.begun h ((L:ℕ)+1) H ∧ R.Reduced s then f s
  else if R.begun h 0 H ∧ R.ready 0 s then R.reset s else (s.1,R.back s)

theorem measurable_prep (h : ℝ) (hf : Measurable f) (t : ℕ) :
    Measurable (R.prep (t := t) h f) := by
  have hp : Measurable (fun H : R.StockHistory L t => R.project h H.1) :=
    (R.cont_project h).measurable.comp measurable_fst
  exact Measurable.ite ((R.measurable_begun h _).inter
    ((R.closed_reduced L).measurableSet.preimage hp)) (hf.comp hp)
    (Measurable.ite ((R.measurable_begun h _).inter
      ((R.closed_ready L 0).measurableSet.preimage hp))
      (R.measurable_reset.comp hp) (hp.fst.prodMk (R.cont_back.measurable.comp hp)))

def prepRule (h : ℝ) (f : R.State L → R.Action) (hf : Measurable f) : R.Policy L z :=
  ⟨fun _ y => R.decode (R.project h y.2.1) (R.prep h f y.2),fun t =>
    R.cont_decode.measurable.comp (((R.cont_project h).measurable.comp measurable_snd.fst).prodMk
      ((R.measurable_prep h hf t).comp measurable_snd))⟩

theorem prep_safe {c : ℝ} {V : R.State L → ℝ} (hf : R.Selector h c V f) :
    R.Safe univ (R.prepRule (z := z) h f hf.1) := by
  intro t u H hH
  refine ⟨(R.feasible_decode h H.1 _).mpr ?_,fun _ => mem_univ _⟩
  have hp := R.physical_project h hH
  change R.Capped _ (R.prep h f H)
  unfold prep; dsimp only
  split_ifs with he hr
  · exact (hf.2 _ he.2).1.1
  · exact (R.reset_spec ⟨hp,hr.2.1⟩ hr.2.2).1.1
  · exact ⟨⟨hp.1,le_rfl⟩,le_rfl⟩

end OWMR.Retail
