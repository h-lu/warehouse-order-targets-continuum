module

public import Solution.PositiveSplit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c : ℝ} {V : R.State L → ℝ}
  {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

theorem CapProblem.unit_sum (H : R.CapProblem h r e c V t l)
    (hp : 0 < e) (hl : (L:ℕ) = 1) :
    (∑ i, t (R.highTail L (R.edge L + e)) i) < e := by
  let Z := R.highTail L (R.edge L + e)
  have hz : Z ∈ R.generated L (R.edge L + e) := R.high_generated _ _
  by_contra! he
  have P := H.base hz le_rfl
  have Q : R.OpenSplit h (R.edge L + e) V Z e (t Z) :=
    ⟨P.nonneg,he,fun _ hn _ => P.least _ hn (R.sum_nonneg hn)⟩
  have heq := H.offset.open_unique H.details hz H.offset.lt.le (H.opt hz
    ⟨hp.le,H.offset.lt.le⟩) Q
  have hh : (∑ _ : Fin R.n, (0:ℝ)) < ∑ i, t Z i := by simpa using hp.trans_le he
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt hh
  have hu := H.strict_if_pos i hi
  rw [benchmark,ite_eq_left hl,heq] at hu
  exact lt_irrefl _ hu

theorem room_proof (R : Retail) : R.roomGoal := by
  intro L h r e H hp
  dsimp only
  intro c V t l G S T
  have P : R.CapProblem h r e c V t l := ⟨H,G,S,T⟩
  have hz := R.high_generated L (R.edge L + e)
  exact ⟨fun i => by
    rcases (P.min hz i).1.1.eq_or_lt with he|hi
    · rw [← he]
      split
      next hl => exact P.positive hz (P.opt hz ⟨hp.le,H.lt.le⟩) (P.unit_sum hp hl) i
      next => exact (H.inside (b := e) ⟨hp,le_add_of_nonneg_left R.d_pos.le⟩ i).1
    · exact P.strict_if_pos i hi,P.unit_sum hp⟩

end OWMR.Retail
