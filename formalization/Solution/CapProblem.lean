module

public import Solution.Separable

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b d : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {v : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

structure CapProblem (R : Retail) {L : ℕ+} (h r e c : ℝ) (V : R.State L → ℝ)
    (t : Tail L → R.Vec) (l : Tail L → ℝ → R.Vec) : Prop where
  offset : R.SmallOffset L h r e
  value : R.FixedValue h (R.edge L + e) c V
  sep : R.Separable h (R.edge L + e) e V t
  splits : R.SmallSplits h (R.edge L + e) r e c V t l

namespace CapProblem
variable (H : R.CapProblem h r e c V t l)
include H

theorem details : R.Detailed (R.edge L + e) e V := H.offset.detailed H.value

theorem min (hz : ζ ∈ R.generated L (R.edge L + e)) :
    R.Individual h (R.edge L + e) e V ζ (t ζ) :=
  fun i => ((H.sep.2.2.1 _ hz).2 i).2.2.2

theorem base (hz : ζ ∈ R.generated L (R.edge L + e)) (hb : b ≤ 0) :
    R.OpenSplit h (R.edge L + e) V ζ b (t ζ) := by
  have hn : 0 ≤ t ζ := fun i => (H.min hz i).1.1
  refine ⟨hn,hb.trans (R.sum_nonneg hn),fun v hv _ => ?_⟩
  rw [H.details.sum _ hz hn,H.details.sum _ hz hv]
  exact add_le_add_right (Finset.sum_le_sum fun i _ => ((H.min hz i).2 _ (hv i)).1) _

theorem opt (hz : ζ ∈ R.generated L (R.edge L + e)) (hb : b ∈ Icc 0 r) :
    R.OpenSplit h (R.edge L + e) V ζ b (l ζ b) := by
  obtain ⟨v,P⟩ := H.offset.open_exists H.details hz b
  exact P.other (((H.splits.2.2 _ hz).2.2.1 b hb).1)

theorem le (hz : ζ ∈ R.generated L (R.edge L + e)) (hb : b ∈ Icc 0 r) : t ζ ≤ l ζ b :=
  ((H.splits.2.2 _ hz).2.2.1 b hb).2.2.1

theorem sum (hz : ζ ∈ R.generated L (R.edge L + e)) (hb : b ∈ Icc 0 r) :
    (∑ i, l ζ b i) = max b (∑ i, t ζ i) :=
  ((H.splits.2.2 _ hz).2.2.1 b hb).2.2.2.2

theorem diff (hz : ζ ∈ R.generated L (R.edge L + e))
    (hb : b ∈ Icc 0 r) (hd : d ∈ Icc 0 r) (i : Fin R.n) :
    l ζ b i - l ζ d i ≤ max (b-d) 0 := by
  obtain ⟨hm,hl⟩ := (H.splits.2.2 _ hz).2.2.2.1 i
  rcases le_total b d with he|he
  · exact (sub_nonpos.mpr (hm hb hd he)).trans (le_max_right _ _)
  · exact (le_abs_self _).trans ((hl _ hb _ hd).trans ((abs_of_nonneg (sub_nonneg.mpr he)).le.trans
      (le_max_left _ _)))

theorem static_opt (hz : ζ ∈ R.generated L (R.edge L + e)) (hb : b ≤ R.d + e)
    (hf : r ≤ b ∨ R.Dormant (R.edge L + e) e ζ) :
    R.OpenSplit h (R.edge L + e) V ζ b (R.staticSplit h b) := by
  have hv := H.offset.static_le hb
  exact ⟨hv.1,hv.2.1,fun _ => H.offset.free_static H.details hz hb hf⟩

theorem dormant_zero (hd : R.Dormant (R.edge L + e) e ζ) : t ζ = 0 := by
  have hs := H.static_opt hd.generated (b := 0)
    (add_nonneg R.d_pos.le H.offset.nonneg) (.inr hd)
  rw [R.static_zero H.offset.rate le_rfl] at hs
  exact H.offset.open_unique H.details hd.generated H.offset.rpos.le (H.base hd.generated le_rfl) hs

end CapProblem
end OWMR.Retail
