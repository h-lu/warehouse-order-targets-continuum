module

public import Solution.SmoothReceipt

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B w : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}
  {f : R.State L → R.Vec} {s : R.State L} {D : ℕ → R.Vec} {u : R.Vec}

namespace CapProblem
variable (P : R.CapProblem h r e c V t l)
variable (hz : ζ ∈ R.generated L (R.edge L + e))
include P hz

theorem full_cap (Q : R.BoxSplit h (R.edge L + e) V ζ B 0 w)
    (i : Fin R.n) (hi : B i ≤ t ζ i) : w i = B i := by
  have hB := Q.mem.1.trans Q.mem.2
  have hn := R.update_nonneg Q.mem.1 i (hB i)
  have hu : Function.update w i (B i) ≤ B := by
    intro j
    rcases eq_or_ne j i with rfl|hj
    · simp
    · rw [Function.update_of_ne hj]; exact Q.mem.2 j
  have hm := Q.least _ ⟨hn,hu⟩ (R.sum_nonneg hn)
  have hl := sub_nonneg.mp ((P.details.update _ hz Q.mem.1 i (hB i)) ▸ sub_nonneg.mpr hm)
  have hj := P.min hz i
  rcases hi.eq_or_lt with he|ht
  · rw [he] at hl ⊢
    exact ((hj.2 _ (Q.mem.1 i)).2 (le_antisymm hl (hj.2 _ (Q.mem.1 i)).1))
  have hh := ((hj.2 _ (hB i)).1.lt_of_ne (fun hh => ht.ne ((hj.2 _ (hB i)).2 hh.symm)))
  have hc := (P.offset.piece_convex P.details hz i).strictAntiOn hj.1.1 ht hh
  by_contra he
  exact hl.not_gt (hc ⟨Q.mem.1 i,Q.mem.2 i⟩ ⟨hB i,le_rfl⟩ ((Q.mem.2 i).lt_of_ne he))

theorem slackW (Q : R.BoxSplit h (R.edge L + e) V ζ B 0 w)
    (hw : b < ∑ i, w i) (ht : b < ∑ i, t ζ i) :
    HasDerivAt (R.fixedW h (R.edge L + e) V ζ B) (deriv (R.fixedM h (R.edge L + e) V ζ) b) b := by
  have hm : R.fixedM h (R.edge L + e) V ζ =ᶠ[𝓝 b]
      (fun _ => R.fixedJ h (R.edge L + e) V ζ (t ζ)) := by
    filter_upwards [eventually_lt_nhds ht] with d hd
    have F := P.base hz le_rfl
    exact (OpenSplit.eq (b := d) (v := t ζ) (R := R)
      ⟨F.nonneg,hd.le,fun v hv _ => F.least v hv (R.sum_nonneg hv)⟩).symm
  have hW : R.fixedW h (R.edge L + e) V ζ B =ᶠ[𝓝 b]
      (fun _ => R.fixedJ h (R.edge L + e) V ζ w) := by
    filter_upwards [eventually_lt_nhds hw] with d hd
    exact BoxSplit.eq (x := w) ⟨Q.mem,hd.le,fun v hv _ => Q.least v hv (R.sum_nonneg hv.1)⟩
  rw [hm.deriv_eq,deriv_const,hW.hasDerivAt_iff]
  exact hasDerivAt_const _ _

theorem small_deriv (hb : b ∈ Ioo 0 r) (hc : ∀ i, b < B i)
    (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V ζ) b) :
    HasDerivAt (R.fixedW h (R.edge L + e) V ζ B) (deriv (R.fixedM h (R.edge L + e) V ζ) b) b := by
  have h₀ := Ioo_subset_Icc_self hb
  by_cases he : ∀ i, t ζ i < B i
  · have hl : ∀ i, l ζ b i < B i := by
      intro i
      have hm := Finset.single_le_sum (s := Finset.univ) (f := fun j => l ζ b j - t ζ j)
        (fun j _ => sub_nonneg.mpr (P.le hz h₀ j)) (Finset.mem_univ i)
      rw [Finset.sum_sub_distrib,P.sum hz h₀] at hm
      rcases le_total b (∑ j, t ζ j) with ht|ht
      · rw [max_eq_right ht] at hm
        linarith [he i]
      · have hu := Finset.single_le_sum (s := Finset.univ) (f := t ζ)
          (fun j _ => (P.min hz j).1.1) (Finset.mem_univ i)
        rw [max_eq_left ht] at hm
        linarith [hc i]
    have hw : R.fixedW h (R.edge L + e) V ζ B =ᶠ[𝓝 b] R.fixedM h (R.edge L + e) V ζ := by
      have he' : ∀ᶠ d in 𝓝 b, ∀ i, d < b + (B i-l ζ b i) :=
        eventually_all.mpr fun i => eventually_lt_nhds (lt_add_of_pos_right _ (sub_pos.mpr (hl i)))
      filter_upwards [Ioo_mem_nhds hb.1 hb.2,he'] with d hd' hu
      have hc' := Ioo_subset_Icc_self hd'
      refine (P.opt hz hc').fits fun i => ?_
      have hj := P.diff hz hc' h₀ i
      rcases max_choice (d-b) 0 with hh|hh <;> rw [hh] at hj <;> linarith [hu i,hl i]
    exact hw.hasDerivAt_iff.mpr hd.hasDerivAt
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hB : 0 ≤ B := fun j => (hb.1.trans (hc j)).le
  obtain ⟨w,Q⟩ := P.box_exists hz hB (R.sum_nonneg hB)
  refine P.slackW hz Q ((hc i).trans_le ?_) (((hc i).trans_le hi).trans_le ?_)
  · rw [← P.full_cap hz Q i hi]
    exact Finset.single_le_sum (s := Finset.univ) (f := w) (fun j _ => Q.mem.1 j) (Finset.mem_univ i)
  · exact Finset.single_le_sum (s := Finset.univ) (f := t ζ)
      (fun j _ => (P.min hz j).1.1) (Finset.mem_univ i)

end CapProblem
end OWMR.Retail
