module

public import Solution.MixValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h β : ℝ} {s : R.State L}
  {π : R.Plan L z} {f : R.State L → R.Action}

theorem discounted_sup (h β : ℝ) (s : R.State L) (π : R.Plan L z) :
    R.discounted h β s π = ⨆ T, R.partialCost h β s π T := by
  unfold discounted
  rw [lintegral_tsum,ENNReal.tsum_eq_iSup_nat]
  · simp only [R.partialCost_sum]
  · intro t
    exact (measurable_const.mul ((R.cont_cost h).measurable.comp
      (R.measurable_path s π t))).ennreal_ofReal.aemeasurable

theorem discount_lower (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s)
    (hπ : R.Follows R.Reduced R.Allowed s π) :
    ENNReal.ofReal (R.infiniteValue h β s) ≤ R.discounted h β s π := by
  rw [R.discounted_sup]
  exact le_of_tendsto (ENNReal.tendsto_ofReal (R.iter_limit hh hβ hs))
    (Eventually.of_forall fun n => (R.iter_lower hh hβ.1 hπ _).trans (le_iSup _ n))

theorem uses_exists (hf : Measurable f) (s : R.State L) (z : Seed) :
    ∃ π : R.Plan L z, R.Uses s π f := by
  obtain ⟨π,hπ⟩ := R.feedback_plan (F := fun _ => f) (fun _ => hf) z
  exact ⟨π,Eventually.of_forall (hπ s)⟩

theorem uses_follows (hs : R.Reduced s) (he : ∀ s, R.Reduced s → R.Allowed s (f s))
    (hu : R.Uses s π f) : R.Follows R.Reduced R.Allowed s π :=
  R.follows_feedback (F := fun _ => f) hs (fun _ => he) hu

theorem discount_attain (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1)
    (he : ∀ s, R.Reduced s → R.CompactChoice s (f s) ∧
      R.infiniteValue h β s = R.dp h β (R.infiniteValue h β) s (f s))
    (hs : R.Reduced s) (hu : R.Uses s π f) :
    R.Follows R.Reduced R.Allowed s π ∧
      R.discounted h β s π = ENNReal.ofReal (R.infiniteValue h β s) := by
  have hπ := R.uses_follows hs (fun _ h' => (he _ h').1.1) hu
  refine ⟨hπ,le_antisymm ?_ (R.discount_lower hh hβ hs hπ)⟩
  rw [R.discounted_sup]
  refine iSup_le fun T => le_trans (le_add_of_nonneg_right (show 0 ≤
    (∫⁻ ω, ENNReal.ofReal (β^T * R.infiniteValue h β (R.path s π ω T).1) ∂R.experiment z) from bot_le)) ?_
  change R.present h β s π T (R.infiniteValue h β) ≤ _
  induction T with
  | zero => simp
  | succ T ih =>
    refine Eq.trans_le (R.present_eq (U := R.infiniteValue h β)
      (R.infinite_test hh hβ) hh hβ.1 hπ T ?_).symm ih
    filter_upwards [hπ,hu] with ω hω hw
    rw [hw]
    exact (he _ (hω T).1).2

theorem discount_equality (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) :
    R.discountValue h β s = ENNReal.ofReal (R.infiniteValue h β s) := by
  apply IsLeast.csInf_eq
  obtain ⟨f,hf,he⟩ := R.infinite_policy L hh hβ
  obtain ⟨π,hu⟩ := R.uses_exists hf s trivialSeed
  refine ⟨⟨_,π,R.discount_attain hh hβ he hs hu⟩,?_⟩
  rintro _ ⟨z,π,hπ,rfl⟩
  exact R.discount_lower hh hβ hs hπ

theorem discount_proof : R.discountGoal := by
  intro L h hh β hb
  have hβ : β ∈ Ico 0 1 := ⟨by linarith [hb.1],hb.2⟩
  obtain ⟨m,hm,hm'⟩ := R.infinite_glb L hh hβ
  refine ⟨m,R.infiniteValue h β,R.iter h β,R.iter_finite _ hh hβ.1,
    ⟨R.convex_infinite _ hh hβ,R.infinite_lsc hh hβ,
      fun B => ⟨_,fun _ hs hB => R.infinite_bound hh hβ hs hB⟩,hm,hm',
      fun s hs => ⟨fun _ ht => (R.infinite_stage hh hβ).more_caps hs ht,
        R.infinite_nonneg hh hβ hs,R.discount_equality hh hβ hs,fun a ha =>
          ⟨(R.infinite_test hh hβ).int _ hs _ ha,R.infinite_le hh hβ hs ha⟩⟩,?_⟩,
    fun _ hs => ⟨R.iter_mono hh hβ.1 hs,R.iter_limit hh hβ hs⟩⟩
  obtain ⟨f,hf,he⟩ := R.infinite_policy L hh hβ
  refine ⟨f,hf,fun s hs => ⟨(he s hs).1,(he s hs).2,?_⟩⟩
  obtain ⟨π,hu⟩ := R.uses_exists hf s trivialSeed
  exact ⟨_,π,hu,R.discount_attain hh hβ he hs hu⟩

end OWMR.Retail
