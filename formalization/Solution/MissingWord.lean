module

public import Solution.SameReceipt

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {a : ℝ} {w : Fin L → R.Vec}

def lastDate (L : ℕ+) : Fin L := ⟨(L:ℕ)-1,by have := L.pos; omega⟩

def wordData (R : Retail) (L : ℕ+) (k : ℕ) (hk : k ≤ 1) (w : Fin L → R.Vec) : Tail L :=
  fun j => ∑ i, w ⟨k+j.val,by omega⟩ i

def wordTail (R : Retail) (L : ℕ+) (a : ℝ) (k : ℕ) (hk : k ≤ 1) (w : Fin L → R.Vec) :
    Tail L := fromPast a (R.wordData L k hk w)

theorem word_past (hw : w ∈ R.wordBox L) (k : ℕ) (hk : k ≤ 1) :
    R.wordData L k hk w ∈ R.past L :=
  fun _ => ⟨R.sum_nonneg (hw _).1,R.sum_le_total (hw _)⟩

theorem word_gen (hw : w ∈ R.wordBox L) (a : ℝ) (k : ℕ) (hk : k ≤ 1) :
    R.wordTail L a k hk w ∈ R.generated L a := ⟨_,R.word_past hw _ hk,rfl⟩

@[fun_prop] theorem cont_wordTail (L : ℕ+) (a : ℝ) (k : ℕ) (hk : k ≤ 1) :
    Continuous (R.wordTail L a k hk) := by
  unfold wordTail wordData
  fun_prop

def missingWord (R : Retail) (L : ℕ+) (i : Fin R.n) : Fin L → R.Vec :=
  fun j => if j.val+1 = (L:ℕ) then Function.update R.A i 0 else R.A

theorem missing_mem (L : ℕ+) (i : Fin R.n) : R.missingWord L i ∈ R.wordBox L := by
  intro j
  unfold missingWord
  split
  · refine ⟨R.update_nonneg R.A_nonneg i le_rfl,fun k => ?_⟩
    rcases eq_or_ne k i with rfl|hk
    · simpa using R.A_nonneg k
    · rw [Function.update_of_ne hk]
  · exact R.upper_box

theorem missing_last (L : ℕ+) (i : Fin R.n) :
    R.missingWord L i (lastDate L) = Function.update R.A i 0 := by
  simp [missingWord,lastDate,Nat.sub_add_cancel L.pos]

theorem missing_total (L : ℕ+) (i : Fin R.n) (hi : R.A i = R.d) :
    (∑ j, R.missingWord L i (lastDate L) j) = R.total - R.d := by
  rw [R.missing_last,R.total_update,hi,zero_sub,← sub_eq_add_neg]; rfl

theorem missing_front (L : ℕ+) (i : Fin R.n) (hi : R.A i = R.d) (e : ℝ) :
    R.edge L + e + R.X L (R.missingWord L i) = e := by
  have he (j : Fin L) : (∑ k, R.missingWord L i j k) =
      R.total - (if j = lastDate L then R.d else 0) := by
    rcases eq_or_ne j (lastDate L) with rfl|hj
    · rw [R.missing_total L i hi,ite_eq_left rfl]
    have h : j.val+1 ≠ (L:ℕ) := fun hx => hj (Fin.ext (by simp only [lastDate]; omega))
    simp only [missingWord,ite_eq_right h,ite_eq_right hj,sub_zero,total]
  simp only [X,he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,edge]
  ring

theorem missing_first (L : ℕ+) (a : ℝ) (i : Fin R.n) :
    R.wordTail L a 0 (by decide) (R.missingWord L i) = R.highTail L a := by
  have he : R.wordData L 0 (by decide) (R.missingWord L i) = fun _ => R.total := by
    funext j
    simp only [wordData,missingWord,ite_eq_right (show 0+j.val+1 ≠ (L:ℕ) by omega),total]
  rw [wordTail,he,highTail]

theorem missing_last_gap (hL : 2 ≤ (L:ℕ)) (a e : ℝ) (he : e < R.d) (i : Fin R.n)
    (hi : R.A i = R.d) : R.Dormant a e (R.wordTail L a 1 le_rfl (R.missingWord L i)) := by
  let j : Fin ((L:ℕ)-1) := ⟨(L:ℕ)-2,by omega⟩
  have hx : (⟨1+j.val,by omega⟩ : Fin L) = lastDate L := by
    ext; simp only [j,lastDate]; omega
  refine ⟨_,R.word_past (R.missing_mem L i) 1 le_rfl,⟨j,?_⟩,rfl⟩
  rw [wordData,hx,R.missing_total L i hi,sub_sub_cancel]
  exact he

end OWMR.Retail
