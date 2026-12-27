module

public import Solution.FixedValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

def laterSlot {L : ℕ+} (i : Fin ((L:ℕ)-1)) : Fin L :=
  Fin.cast (Nat.sub_add_cancel L.pos) i.succ

theorem later_val (j : Fin ((L:ℕ)-1)) : (laterSlot (L := L) j).val = j.val + 1 := rfl

theorem slot_cases (i : Fin L) :
    i = ⟨0,L.pos⟩ ∨ ∃ j, i = laterSlot (L := L) j := by
  rcases i with ⟨_|k,h⟩
  · exact .inl rfl
  · exact .inr ⟨⟨k,by omega⟩,rfl⟩

@[simp] theorem front_assemble (r : R.Vec) (b : ℝ) (ζ : Tail L) :
    R.front (R.assemble r b ζ) = b :=
  Fin.cons_zero (α := fun _ => ℝ) b ζ

@[simp] theorem assemble_later (r : R.Vec) (b : ℝ) (ζ : Tail L) (i : Fin ((L:ℕ)-1)) :
    (R.assemble r b ζ).2 (laterSlot (L := L) i) = ζ i :=
  Fin.cons_succ (α := fun _ => ℝ) b ζ i

@[simp] theorem tail_assemble (r : R.Vec) (b : ℝ) (ζ : Tail L) :
    R.tail (R.assemble r b ζ) = ζ := funext (R.assemble_later r b ζ)

@[simp] theorem reassemble (s : R.State L) :
    R.assemble s.1 (R.front s) (R.tail s) = s := by
  refine Prod.ext rfl (funext fun i => ?_)
  rcases slot_cases i with rfl|⟨j,rfl⟩
  · exact R.front_assemble _ _ _
  · exact R.assemble_later _ _ _ _

@[fun_prop] theorem cont_tail : Continuous (fun s : R.State L => R.tail s) := by
  unfold tail
  fun_prop

@[fun_prop] theorem cont_assemble :
    Continuous (fun q : R.Vec × ℝ × Tail L => R.assemble q.1 q.2.1 q.2.2) := by
  apply Continuous.prodMk continuous_fst
  apply continuous_pi
  intro i
  rcases slot_cases i with rfl|⟨j,rfl⟩
  · exact continuous_snd.fst.congr (fun q => (R.front_assemble q.1 q.2.1 q.2.2).symm)
  · exact ((continuous_apply j).comp continuous_snd.snd).congr
      (fun q => (R.assemble_later q.1 q.2.1 q.2.2 j).symm)

@[simp] theorem fixedNext_tail (s : R.State L) (a : ℝ) (v D : R.Vec) :
    R.fixedNext a (R.tail s) v D = R.nextState s (v,a) D := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [fixedNext,nextState]
  split
  next hj =>
    exact congrArg (· + ∑ i, D i)
      (R.assemble_later 0 0 (R.tail s) ⟨j.val,by omega⟩)
  next => rfl

theorem fixed_objective (s : R.State L) (h a : ℝ) (V : R.State L → ℝ) (v : R.Vec) :
    R.objective h V s (v,a) = R.refCost h - h*R.front s + R.fixedJ h a V (R.tail s) v := by
  simp only [objective,cost,allocationCost,fixedJ,continuation,fixedNext_tail]
  ring

end OWMR.Retail
