module

public import Solution.FixedTest

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a h β : ℝ}
  {z : Seed} {π : R.Plan L z}

namespace FixedParams
variable (H : R.FixedParams L h a β)
include H

theorem lower (hs : s ∈ R.fixedSet L a)
    (hπ : R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π) :
    ENNReal.ofReal (R.fixedPV h a β s) ≤ R.discounted h β s π := by
  rw [R.discounted_sup]
  exact le_of_tendsto (ENNReal.tendsto_ofReal (H.limit hs))
    (Eventually.of_forall fun n => (R.fixed_partial_le H.rate H.coord H.discount.1 hπ n).trans
      (le_iSup _ n))

theorem attain (hs : s ∈ R.fixedSet L a) (z : Seed) :
    ∃ π : R.Plan L z, R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π ∧
      R.discounted h β s π = ENNReal.ofReal (R.fixedPV h a β s) ∧
      ∀ᵐ ω ∂R.experiment z, ∀ t i, (R.path s π ω t).2.1 i ≤ R.LA L := by
  obtain ⟨f,hf,he⟩ := H.stage.selector H.coord
  obtain ⟨π,hu⟩ := R.uses_exists (hf.prodMk (measurable_const (a := a))) s z
  have hπ := R.follows_fixed H.coord.2.le hs (f := f) (fun _ ht => (he _ ht).1) hu
  refine ⟨π,hπ,le_antisymm ?_ (H.lower hs hπ),?_⟩
  · let V := R.fixedPV (L := L) h a β
    have hv := R.fixed_test H.coord.2.le H.cont (fun _ => H.nonneg)
    rw [R.discounted_sup]
    refine iSup_le fun T => le_trans (le_add_of_nonneg_right (show 0 ≤
      (∫⁻ ω, ENNReal.ofReal (β^T * R.fixedTest a V (R.path s π ω T).1)
        ∂R.experiment z) from bot_le)) ?_
    change R.present h β s π T (R.fixedTest a V) ≤ _
    induction T with
    | zero => rw [R.present_zero,R.fixedTest_eq _ hs]
    | succ T ih =>
      refine Eq.trans_le (R.present_eq (U := R.fixedTest a V) hv H.rate H.discount.1
        (R.fixed_follows hπ) T ?_).symm ih
      filter_upwards [hπ,hu] with ω hw hx
      obtain ⟨ha,hb⟩ := he _ (hw T).1
      rw [R.fixedTest_eq _ (hw T).1,hx T,R.fixed_dp _ _ _ H.coord.2.le (hw T).1 ha]
      exact hb
  · filter_upwards [hπ,hu] with ω hw hx t
    obtain ⟨ha,hb⟩ := he _ (hw t).1
    rw [hx t]
    exact H.cap (hw t).1 ha hb

theorem identifies (hs : s ∈ R.fixedSet L a) :
    R.fixedDiscount h a β s = ENNReal.ofReal (R.fixedPV h a β s) := by
  obtain ⟨π,hπ,he,_⟩ := H.attain hs trivialSeed
  refine le_antisymm (sInf_le ⟨trivialSeed,π,hπ,he⟩) (le_sInf ?_)
  rintro v ⟨z,ρ,hρ,rfl⟩
  exact H.lower hs hρ

end FixedParams
end OWMR.Retail
