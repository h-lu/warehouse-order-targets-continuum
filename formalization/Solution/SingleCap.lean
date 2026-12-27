module

public import Solution.Generated

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e b : ℝ} {ζ : Tail L} {v D : R.Vec}

namespace SmallOffset
variable (H : R.SmallOffset L h r e)
include H

theorem rate : h ∈ R.rates := H.1
theorem rpos : 0 < r := H.2.1
theorem small : 5*r < R.d := H.2.2.1
theorem below (i : Fin R.n) : 2*r < R.u i h := (H.2.2.2.1 i).2
theorem nonneg : 0 ≤ e := H.2.2.2.2.1.1
theorem lt : e < r := H.2.2.2.2.1.2
theorem coord : R.edge L + e ∈ Ioo (-R.LA L) 0 := H.2.2.2.2.2.1
theorem total : R.d + e < R.total := H.2.2.2.2.2.2.1

theorem static (hb : b ∈ Ioc 0 (R.d + e)) : R.Split h b (R.staticSplit h b) :=
  (H.2.2.2.2.2.2.2 _ hb).1

theorem unique (hb : b ∈ Ioc 0 (R.d + e)) (hv : R.Split h b v) : v = R.staticSplit h b :=
  (H.2.2.2.2.2.2.2 _ hb).2.1 _ hv

theorem inside (hb : b ∈ Ioc 0 (R.d + e)) (i : Fin R.n) :
    R.staticSplit h b i ∈ Ioo 0 (R.u i h) :=
  ((H.2.2.2.2.2.2.2 _ hb).2.2 i).1

theorem large (hb : b ∈ Icc r (R.d + e)) (i : Fin R.n) :
    e < R.staticSplit h b i ∧ R.staticSplit h b i < b-e :=
  ((H.2.2.2.2.2.2.2 _ ⟨H.rpos.trans_le hb.1,hb.2⟩).2.2 i).2 hb.1

theorem only_one (hd : D ∈ R.box) (hb : b ≤ R.d + e - (R.total - ∑ i, D i)) (hp : 0 < b)
    {i j : Fin R.n} (hi : D i < r) (hj : D j < r) : i = j := by
  by_contra hn
  have h₁ := Finset.add_le_sum (s := Finset.univ) (f := fun k => R.A k - D k)
    (fun k _ => sub_nonneg.mpr (hd.2 k)) (Finset.mem_univ i) (Finset.mem_univ j) hn
  rw [Finset.sum_sub_distrib] at h₁
  change _ ≤ R.total - _ at h₁
  linarith [R.d_le i,R.d_le j,H.lt,H.small,H.rpos]

omit H in
theorem front_le (hζ : ζ ∈ R.generated L (R.edge L + e)) (v D : R.Vec) :
    R.front (R.fixedNext (R.edge L + e) ζ v D) ≤ R.d + e - (R.total - ∑ i, D i) := by
  obtain ⟨w,hw,rfl⟩ := hζ
  rw [R.generated_front,edge]
  have hm := R.sum_past hw
  unfold LA at hm
  linarith

omit H in
theorem cap_le (hζ : ζ ∈ R.generated L (R.edge L + e)) (v : R.Vec) (hd : D ∈ R.box)
    (i : Fin R.n) : R.front (R.fixedNext (R.edge L + e) ζ v D) ≤ D i + e := by
  linarith [SmallOffset.front_le hζ v D,R.demand_loss hd i,R.d_le i]

theorem successor (hζ : ζ ∈ R.generated L (R.edge L + e)) (hv : 0 ≤ v) (hd : D ∈ R.box) :
    R.fixedNext (R.edge L + e) ζ v D ∈ R.fixedSet L (R.edge L + e) := by
  have hb := SmallOffset.front_le hζ v D
  obtain ⟨w,hw,rfl⟩ := hζ
  exact R.generated_in H.coord.2.le hw hv hd (by linarith [H.total])

omit H in
theorem renew (hζ : ζ ∈ R.generated L (R.edge L + e)) (v : R.Vec) (hd : D ∈ R.box) :
    R.tail (R.fixedNext (R.edge L + e) ζ v D) ∈ R.generated L (R.edge L + e) := by
  obtain ⟨w,hw,rfl⟩ := hζ
  rw [R.generated_tail]
  exact ⟨_,R.past_renew hw ⟨R.sum_nonneg hd.1,R.sum_le_total hd⟩,rfl⟩

end SmallOffset

theorem singleCap_proof (R : Retail) : R.singleCapGoal := by
  intro L h r e H
  dsimp only
  intro ζ hζ v hv D hd
  have hb := SmallOffset.front_le hζ v D
  have hi := SmallOffset.cap_le hζ v hd
  refine ⟨H.successor hζ hv hd,SmallOffset.renew hζ v hd,hb,by linarith [H.total],hi,fun hl i => ?_,
    fun hp _ _ => H.only_one hd hb hp.1⟩
  exact (H.large ⟨hl,hb.trans (sub_le_self _ (sub_nonneg.mpr (R.sum_le_total hd)))⟩ i).2.trans_le
    (by linarith [hi i])

end OWMR.Retail
