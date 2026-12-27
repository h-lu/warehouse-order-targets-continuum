module

public import Solution.CapEqual

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e a : ℝ} {V U : R.State L → ℝ}
  {ζ : Tail L} {D v : R.Vec}

theorem Dormant.generated (hz : R.Dormant a e ζ) : ζ ∈ R.generated L a := by
  obtain ⟨w,hw,_,rfl⟩ := hz
  exact ⟨_,hw,rfl⟩

theorem Dormant.long (hz : R.Dormant a e ζ) : 2 ≤ (L:ℕ) := by
  obtain ⟨_,_,⟨j,_⟩,_⟩ := hz
  have := j.isLt
  omega

theorem Dormant.low (hz : R.Dormant (R.edge L + e) e ζ) (hd : D ∈ R.box) (i : Fin R.n) :
    R.front (R.fixedNext (R.edge L + e) ζ v D) < D i := by
  obtain ⟨w,hw,⟨j,hj⟩,rfl⟩ := hz
  have ht := Finset.single_le_sum (s := Finset.univ) (f := fun j => R.total - w j)
    (fun j _ => sub_nonneg.mpr (hw j).2) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub L.pos,Nat.cast_one] at ht
  rw [R.generated_front,edge]
  linarith [R.demand_loss hd i,R.d_le i]

theorem tail_dormant (hl : 2 ≤ (L:ℕ)) (hζ : ζ ∈ R.generated L a) (hd : D ∈ R.box)
    (he : e < R.total - ∑ i, D i) :
    R.Dormant a e (R.tail (R.fixedNext a ζ v D)) := by
  obtain ⟨w,hw,rfl⟩ := hζ
  refine ⟨_,R.past_renew hw ⟨R.sum_nonneg hd.1,R.sum_le_total hd⟩,
    ⟨⟨(L:ℕ)-1-1,by omega⟩,?_⟩,(R.generated_tail _ _ _ _).symm⟩
  rw [renew_last _ _ (by omega)]
  exact he

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (P : R.FStep h (R.edge L + e) 1 U V)
  (S : R.Detailed (R.edge L + e) e V)
include H P S

theorem cap_cases (hζ : ζ ∈ R.generated L (R.edge L + e)) (hd : D ∈ R.box) :
    R.CapForm e (fun v => U (R.fixedNext (R.edge L + e) ζ v D)) := by
  let b := R.front (R.fixedNext (R.edge L + e) ζ 0 D)
  rcases le_or_gt r b with hl|hl
  · exact CapForm.constant H.nonneg (fun _ => H.large_caps P S hζ hd hl)
  rcases le_or_gt b 0 with hb|hb
  · have ht := SmallOffset.renew hζ 0 hd
    exact P.slack_form S H.nonneg hd (fun _ hv => H.successor hζ hv hd) hb
      (H.flat_caps P S hζ hd) (H.piece_min S ht) ht
  by_cases hD : ∀ i, r ≤ D i
  · exact CapForm.constant H.nonneg (fun _ => H.small_caps P S hζ hd hl.le hD)
  push Not at hD
  obtain ⟨i,hi⟩ := hD
  refine CapForm.single H.nonneg i (fun v w hv hw he => H.equal_caps P S hζ hd hv hw ?_)
    (H.flat_caps P S hζ hd)
  intro j
  rcases eq_or_ne j i with rfl|hj
  · exact .inl he
  have hj' := le_of_not_gt (fun hu => hj (H.only_one hd (SmallOffset.front_le hζ 0 D) hb hu hi))
  exact .inr ((max_le hl.le H.lt.le).trans ((hj').trans (le_add_of_nonneg_left
    (le_min (hv j) (hw j)))))

theorem dormant_caps (hz : R.Dormant (R.edge L + e) e ζ) (hd : D ∈ R.box) (hv : 0 ≤ v) :
    U (R.fixedNext (R.edge L + e) ζ v D) = U (R.fixedNext (R.edge L + e) ζ (R.allAt e) D) := by
  let b := R.front (R.fixedNext (R.edge L + e) ζ 0 D)
  have hζ := hz.generated
  rcases le_or_gt r b with hl|hl
  · exact H.large_caps P S hζ hd hl hv
  rcases le_or_gt (R.total - ∑ i, D i) e with he|he
  · exact H.small_caps P S hζ hd hl.le (fun i => by
      linarith [H.small,H.rpos,H.lt,R.demand_loss hd i,R.d_le i]) hv
  refine H.static_caps P S hζ hd (.inr (tail_dormant hz.long hζ hd he)) ?_ hv
  have hs := H.static_le (b := b) ((SmallOffset.front_le hζ 0 D).trans
    (sub_le_self _ (sub_nonneg.mpr (R.sum_le_total hd))))
  intro i
  have hi := Finset.single_le_sum (s := Finset.univ) (f := R.staticSplit h b)
    (fun j _ => hs.1 j) (Finset.mem_univ i)
  rw [R.split_sum H.rate hs] at hi
  exact hi.trans (max_le (hz.low hd i).le (hd.1 i))

end SmallOffset
end OWMR.Retail
