module

public import Solution.SlopeBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

namespace CapProblem
variable (H : R.CapProblem h r e c V t l) (hz : ζ ∈ R.generated L (R.edge L + e))
include H hz

theorem excluded (hB : 0 ≤ B) (hb : b ∈ Ioo 0 r) (hs : b < ∑ i, B i)
    (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V ζ) b)
    (hp : 0 < deriv (R.fixedM h (R.edge L + e) V ζ) b) (he : ¬ l ζ b ≤ B) :
    deriv (R.fixedM h (R.edge L + e) V ζ) b <
      derivWithin (R.fixedW h (R.edge L + e) V ζ B) (Iio b) b := by
  obtain ⟨w,Q⟩ := H.box_exists hz hB hs.le
  have P := H.opt hz (Ioo_subset_Icc_self hb)
  have hn : ¬ l ζ b ≤ w := fun hl => he (hl.trans Q.mem.2)
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, l ζ b j ≤ w j from hn)
  have hex : ∃ i, l ζ b i < w i := by
    by_contra! hl
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hl i)
      ⟨j,Finset.mem_univ _,not_le.mp hj⟩
    exact (H.open_exact hz P hd hp).symm.not_lt (Q.total.trans_lt hlt)
  obtain ⟨i,hi⟩ := hex
  have hw : w i ≤ r := (H.details.component_bound H.offset.rate hz H.offset.nonneg Q.mem.1
    (b := b) (fun _ hn hl => Q.least _ ⟨hn,hl.trans Q.mem.2⟩) i).trans
      (max_le hb.2.le H.offset.lt.le)
  obtain ⟨x,h₁,h₂⟩ := exists_between hi
  have h₃ := H.increase_cost hz P hd i h₁
  have h₄ := H.decrease_cost hz Q hs i (P.nonneg i) hi
  exact h₃.trans_lt (((H.offset.piece_strict H.details hz i).secant_strict_mono
    ⟨P.nonneg i,hi.le.trans hw⟩ ⟨(P.nonneg i).trans h₁.le,h₂.le.trans hw⟩
    ⟨Q.mem.1 i,hw⟩ h₁.ne' hi.ne' h₂).trans_le h₄)

theorem left_fits (hb : b ∈ Ioo 0 r)
    (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V ζ) b) (he : l ζ b ≤ B) :
    derivWithin (R.fixedW h (R.edge L + e) V ζ B) (Iio b) b =
      deriv (R.fixedM h (R.edge L + e) V ζ) b := by
  have h' : R.fixedW h (R.edge L + e) V ζ B =ᶠ[𝓝[<] b] R.fixedM h (R.edge L + e) V ζ := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds hb.1)] with d hd hp
    have hx : d ∈ Icc 0 r := ⟨hp.le,(show d < b from hd).le.trans hb.2.le⟩
    exact (H.opt hz hx).fits (fun i => (((H.splits.2.2 _ hz).2.2.2.1 i).1 hx
      (Ioo_subset_Icc_self hb) (le_of_lt hd)).trans (he i))
  exact (h'.derivWithin_eq ((H.opt hz (Ioo_subset_Icc_self hb)).fits he)).trans
    (hd.derivWithin (uniqueDiffWithinAt_Iio _))

end CapProblem

theorem capSlope_proof (R : Retail) : R.capSlopeGoal := by
  intro L h r e H
  dsimp only
  intro c V t l G S T s hs hz hb hu hd
  have P : R.CapProblem h r e c V t l := ⟨H,G,S,T⟩
  have hn := hs.1.2
  have hp : 0 ≤ R.slopeM h (R.edge L + e) V s := (P.M_mono hz).deriv_nonneg
  refine ⟨hp,?_,fun hl => P.excluded hz hn hb hu hd hl⟩
  rcases hp.eq_or_lt with he|hl
  · rw [← he]
    exact (div_nonneg (sub_nonneg.mpr (P.W_mono hz hn hb.1.le hu.le))
      (sub_nonneg.mpr hb.1.le)).trans (P.W_slope hz hn hb.1 hu)
  by_cases hf : l (R.tail s) (R.front s) ≤ s.1
  · exact (P.left_fits hz hb hd hf).ge
  · exact (P.excluded hz hn hb hu hd hl hf).le

end OWMR.Retail
