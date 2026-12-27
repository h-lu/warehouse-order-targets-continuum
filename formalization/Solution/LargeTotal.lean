module

public import Solution.TotalSlack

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
include P

theorem large_action (A : R.Arrived (R.edge L + e) e s)
    (F : R.FixedSelector h (R.edge L + e) c V f) (hl : r ≤ R.front s) :
    f s = R.staticSplit h (R.front s) := by
  have H := P.offset
  have hb : R.front s ∈ Icc r (R.d + e) := ⟨hl,A.bound⟩
  have hv := F.2 _ A.mem
  have hf : R.staticSplit h (R.front s) ≤ s.1 :=
    fun i => (H.large hb i).2.le.trans (sub_le_iff_le_add.mpr (A.cap i))
  have ho := (P.static_opt A.generated A.bound (.inl hl)).constrained P.value A.mem rfl rfl hf
  have he := ((P.value.split_iff A.mem hv.1).2.mp hv).trans
    ((P.value.split_iff A.mem ho.1).2.mp ho).symm
  rw [P.details.sum _ A.generated hv.1.2,P.details.sum _ A.generated ho.1.2] at he
  simp only [piece,Finset.sum_add_distrib] at he
  have hn : (∑ i, R.correction (R.edge L + e) e V (R.tail s) i (R.staticSplit h (R.front s) i)) ≤
      ∑ i, R.correction (R.edge L + e) e V (R.tail s) i (f s i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [P.details.flat A.generated _ (H.large hb i).1.le]
    rcases le_total e (f s i) with h|h
    · rw [P.details.flat A.generated _ h]
    · exact (P.details.flat A.generated i le_rfl).ge.trans
        (H.correction_anti P.details.toCapShape A.generated i (hv.1.2 i) H.nonneg h)
  have ht : R.front s ≤ ∑ i, f s i := hv.1.1.1.1
  refine H.unique ⟨H.rpos.trans_le hl,A.bound⟩ ⟨hv.1.2,ht,le_antisymm ?_ (R.m_le H.rate ht)⟩
  rw [← (H.static_le A.bound).2.2]
  unfold allocationCost
  linarith

theorem large_deriv (A : R.Arrived (R.edge L + e) e s)
    (hb : R.front s ∈ Ioo r (R.d + e))
    (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V (R.tail s)) (R.front s)) :
    HasDerivAt (R.fixedW h (R.edge L + e) V (R.tail s) s.1)
      (R.slopeM h (R.edge L + e) V s) (R.front s) := by
  have H := P.offset
  have hl (i) : R.staticSplit h (R.front s) i < s.1 i :=
    (H.large (Ioo_subset_Icc_self hb) i).2.trans_le (sub_le_iff_le_add.mpr (A.cap i))
  have hn : ∀ᶠ d in 𝓝 (R.front s), ∀ i, d < R.front s + (s.1 i - R.staticSplit h (R.front s) i) :=
    eventually_all.mpr fun i => eventually_lt_nhds (lt_add_of_pos_right _ (sub_pos.mpr (hl i)))
  have hw : R.fixedW h (R.edge L + e) V (R.tail s) s.1 =ᶠ[𝓝 (R.front s)]
      R.fixedM h (R.edge L + e) V (R.tail s) := by
    filter_upwards [Ioo_mem_nhds hb.1 hb.2,hn] with d hd hu
    refine (P.static_opt A.generated hd.2.le (.inl hd.1.le)).fits fun i => ?_
    rcases le_total d (R.front s) with he|he
    · exact (R.static_mono h i he).trans (hl i).le
    have hm := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => R.staticSplit h d j - R.staticSplit h (R.front s) j)
      (fun j _ => sub_nonneg.mpr (R.static_mono h j he)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,R.split_sum H.rate (H.static_le hd.2.le),
      R.split_sum H.rate (H.static_le hb.2.le),max_eq_left (H.rpos.trans hd.1).le,
      max_eq_left (H.rpos.trans hb.1).le] at hm
    linarith [hu i]
  exact hw.hasDerivAt_iff.mpr hd.hasDerivAt

theorem away_deriv (A : R.Arrived (R.edge L + e) e s)
    (h₀ : R.front s ≠ 0) (hr : R.front s ≠ r) (he : R.front s ≠ R.d + e)
    (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V (R.tail s)) (R.front s))
    (hf : R.front s ∈ Ioo 0 r → ∀ i, R.front s < s.1 i) :
    HasDerivAt (R.fixedW h (R.edge L + e) V (R.tail s) s.1)
      (R.slopeM h (R.edge L + e) V s) (R.front s) := by
  rcases hr.lt_or_gt with hu|hu
  · rcases h₀.lt_or_gt with hl|hl
    · obtain ⟨w,Q⟩ := P.box_exists A.generated A.mem.1.2 (R.sum_nonneg A.mem.1.2)
      exact P.slackW A.generated Q (hl.trans_le Q.total)
        (hl.trans_le (P.base A.generated le_rfl).total)
    · exact P.small_deriv A.generated ⟨hl,hu⟩ (hf ⟨hl,hu⟩) hd
  exact P.large_deriv A ⟨hu,A.bound.lt_of_ne he⟩ hd

end CapProblem
end OWMR.Retail
