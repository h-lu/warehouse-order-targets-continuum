module

public import Solution.Fit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ} {h a : ℝ}

theorem split_increase (hh : h ∈ R.rates) (i : Fin R.n) {b b' : ℝ}
    (hb : b < b') (hb' : 0 < b') (ht : b' ≤ R.turn h) {v v' : R.Vec}
    (hv : R.Split h b v) (hv' : R.Split h b' v') : v i < v' i := by
  rw [R.split_unique hh (R.middle_turn hh (hb.le.trans ht)).1 hv,
    R.split_unique hh (R.middle_turn hh ht).1 hv']
  have hle : max b 0 < b' := max_lt hb hb'
  have he : R.greedy h b = R.greedy h (max b 0) := by
    funext k
    simp only [greedy,max_assoc,max_self]
  rw [he]
  exact R.greedy_strict hh i ⟨le_max_right _ _,hle.le.trans ht⟩ ⟨hb'.le,ht⟩ hle

theorem window_diff (w : Fin (L+1) → R.Vec) :
    R.X L (fun j => w j.castSucc) + ∑ i, w (Fin.last L) i =
      (∑ i, w 0 i) + R.X L (fun j => w j.succ) :=
  (Fin.sum_univ_castSucc (fun j => ∑ i, w j i)).symm.trans (Fin.sum_univ_succ _)

theorem rising_word (hL : 0 < L) (i : Fin R.n) (hi : R.A i = R.d) {x : ℝ}
    (hx : 0 < x) (hx' : x ≤ (L:ℝ) * R.total - R.d) :
    ∃ w ∈ R.wordBox (L+1), w 0 = 0 ∧ w (Fin.last L) i = 0 ∧
      R.X L (fun j => w j.castSucc) < R.X L (fun j => w j.succ) ∧
      R.X L (fun j => w j.succ) = x := by
  obtain _|n := L
  · omega
  let c := ((n+1:ℕ):ℝ) * R.total - R.d
  have hc : 0 < c := hx.trans_le hx'
  let r := x/c
  have hr : 0 < r := div_pos hx hc
  have hr' : r ≤ 1 := (div_le_one hc).mpr hx'
  let d : R.Vec := fun j => r * R.A j
  let e : R.Vec := Function.update d i 0
  have hd : d ∈ R.box :=
    ⟨fun j => mul_nonneg hr.le (R.A_nonneg j), fun j => mul_le_of_le_one_left (R.A_nonneg j) hr'⟩
  have he : e ∈ R.box := by
    constructor <;> intro j <;> by_cases hj : j = i
    · simp [e,hj]
    · simpa [e,hj] using hd.1 j
    · simpa [e,hj] using R.A_nonneg i
    · simpa [e,hj] using hd.2 j
  have hd' : ∑ j, d j = r * R.total := (Finset.mul_sum _ _ _).symm
  have he' : ∑ j, e j = r * (R.total - R.d) := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i) d 0,Finset.sdiff_singleton_eq_erase,
      Finset.sum_erase_eq_sub (Finset.mem_univ _),hd',zero_add,mul_sub,← hi]
  let tail := Fin.snoc (α := fun _ => R.Vec) (fun _ : Fin n => d) e
  let w := Fin.cons (α := fun _ => R.Vec) 0 tail
  have h0 : w 0 = 0 := Fin.cons_zero ..
  have hlast : w (Fin.last (n+1)) = e := by simp [w,tail]
  refine ⟨w,?_,h0,by simp [hlast,e],?_,?_⟩
  · intro j
    induction j using Fin.cases with
    | zero => rw [h0]; exact ⟨le_rfl,R.A_nonneg⟩
    | succ j =>
      simp only [w,Fin.cons_succ]
      induction j using Fin.lastCases with
      | last => simpa [tail] using he
      | cast j => simpa [tail] using hd
  · have h := R.window_diff w
    rw [hlast,he',h0] at h
    simp only [Pi.zero_apply,Finset.sum_const_zero,zero_add] at h
    exact (lt_add_of_pos_right _ (mul_pos hr (sub_pos.mpr R.d_lt_total))).trans_eq h
  · unfold X
    rw [Fin.sum_univ_castSucc]
    simp only [w,tail,Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last,hd',he',
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = r * c := by dsimp [c]; push_cast; ring
      _ = x := div_mul_cancel₀ _ hc.ne'

theorem conflict_point (hL : 0 < L) (hh : h ∈ R.rates)
    (ha : R.BestReceipt L h a) (hedge : R.edge L < a) :
    ∃ (i : Fin R.n) (w : Fin (L+1) → R.Vec),
      R.A i = R.d ∧ w ∈ R.wordBox (L+1) ∧ w 0 = 0 ∧ w (Fin.last L) i = 0 ∧
      (let b := a + R.X L (fun j => w j.castSucc)
       let b' := a + R.X L (fun j => w j.succ)
       b < b' ∧ 0 < b' ∧ b' < R.turn h ∧
         ∀ v v', R.Split h b v → R.Split h b' v' → v i < v' i) := by
  obtain ⟨i,hi,_⟩ := R.min_index R.A
  obtain ⟨a',ha',_,ht,_⟩ := R.root_receipt hh hL
  have he := (ha a').2 (le_antisymm (ha' a).1 (ha a').1)
  subst a'
  have hneg := R.edge_neg hL
  obtain ⟨b,hb,hb'⟩ := exists_between (show max a 0 < min (a - R.edge L) (R.turn h) from
    lt_min (max_lt (by linarith) (sub_pos.mpr hedge)) (max_lt ht (R.turn_pos hh)))
  have hle := lt_min_iff.mp hb'
  have hlt := max_lt_iff.mp hb
  obtain ⟨w,hw,h0,hlast,hx,hx'⟩ :=
    R.rising_word hL i hi.symm (sub_pos.mpr hlt.1) (by unfold edge at hle; linarith [hle.1])
  refine ⟨i,w,hi.symm,hw,h0,hlast,?_⟩
  dsimp only
  rw [hx',add_sub_cancel]
  have h : a + R.X L (fun j => w j.castSucc) < b := by linarith
  exact ⟨h,hlt.2,hle.2,fun _ _ => R.split_increase hh i h hlt.2 hle.2.le⟩

end OWMR.Retail
