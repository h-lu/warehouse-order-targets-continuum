module

public import Solution.CapProblem

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h r e b d : ℝ} {D : R.Vec} {ζ : Tail L}

def InteriorDay (D : R.Vec) := ∀ i, D i ∈ Ioo 0 (R.A i)

theorem inside_day : ∀ᵐ D ∂R.day, R.InteriorDay D := by
  refine ae_all_iff.mpr fun i => ?_
  have hn (x : ℝ) : ∀ᵐ D ∂R.day, D i ≠ x :=
    Measure.tendsto_eval_ae_ae (μ := fun k => (R.demand k : Measure ℝ)) (i := i) (ae_avoid x)
  filter_upwards [R.day_ae,hn 0,hn (R.A i)] with D hd h₁ h₂
  exact ⟨(hd.1 i).lt_of_ne h₁.symm,(hd.2 i).lt_of_ne h₂⟩

theorem InteriorDay.mem {R : Retail} {D : R.Vec} (hd : R.InteriorDay D) : D ∈ R.box :=
  ⟨fun i => (hd i).1.le,fun i => (hd i).2.le⟩

theorem InteriorDay.loss {R : Retail} {D : R.Vec} (hd : R.InteriorDay D) (i : Fin R.n) :
    R.A i - D i < R.total - ∑ j, D j := by
  obtain ⟨j,hj⟩ := R.other_store i
  have ht := Finset.add_le_sum (s := Finset.univ) (f := fun k => R.A k - D k)
    (fun k _ => sub_nonneg.mpr (hd k).2.le) (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
  rw [Finset.sum_sub_distrib] at ht
  exact (lt_add_of_pos_right _ (sub_pos.mpr (hd j).2)).trans_le ht

theorem InteriorDay.strict_cap {R : Retail} {D : R.Vec} (hd : R.InteriorDay D)
    (hz : ζ ∈ R.generated L (R.edge L + e)) (i : Fin R.n) (v : R.Vec) :
    R.front (R.fixedNext (R.edge L + e) ζ v D) < e + D i := by
  linarith [SmallOffset.front_le hz v D,hd.loss i,R.d_le i]

theorem SmallOffset.static_rise {R : Retail} (H : R.SmallOffset L h r e)
    (hb : b ≤ R.d + e) (i : Fin R.n) :
    R.staticSplit h b i - R.staticSplit h e i ≤ max (b-e) 0 := by
  rcases le_total b e with he|he
  · exact (sub_nonpos.mpr (R.static_mono h i he)).trans (le_max_right _ _)
  have hn := H.static_le (b := e) (le_add_of_nonneg_left R.d_pos.le)
  have ht := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => R.staticSplit h b j - R.staticSplit h e j)
    (fun j _ => sub_nonneg.mpr (R.static_mono h j he)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,R.split_sum H.rate (H.static_le hb),R.split_sum H.rate hn,
    max_eq_left (H.nonneg.trans he),max_eq_left H.nonneg] at ht
  exact ht.trans (le_max_left _ _)

theorem unit_tail (hl : (L:ℕ) = 1) (ζ η : Tail L) : ζ = η := by
  ext i
  have := i.isLt
  omega

theorem high_loss (he : b = R.d + e - (R.total - ∑ i, D i)) (hr : 5*r < R.d)
    (hp : 0 < r) (hb : b < r) : e < R.total - ∑ i, D i := by linarith

end OWMR.Retail
