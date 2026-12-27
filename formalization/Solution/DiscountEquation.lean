module

public import Solution.DiscountLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β : ℝ} {s : R.State L}

theorem infinite_le (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1)
    (hs : R.Reduced s) {a} (ha : R.Allowed s a) :
    R.infiniteValue h β s ≤ R.dp h β (R.infiniteValue h β) s a :=
  le_of_tendsto_of_tendsto ((R.iter_limit hh hβ hs).comp (tendsto_add_atTop_nat 1))
    (R.dp_limit hh hβ hs ha) (Eventually.of_forall fun n =>
      (R.iter_stage hh hβ.1 n).le _ hs _ ha)

theorem infinite_eq (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) :
    ∃ a, R.CompactChoice s a ∧
      R.infiniteValue h β s = R.dp h β (R.infiniteValue h β) s a := by
  choose u hu he using fun n => (R.iter_spec h β n hs).2
  obtain ⟨a,ha,φ,hφ,hlim⟩ := (R.choice_compact hs).tendsto_subseq (x := u) hu
  refine ⟨a,ha,le_antisymm (R.infinite_le hh hβ hs ha.1)
    (le_of_tendsto (R.dp_limit hh hβ hs ha.1) (Eventually.of_forall fun n => ?_))⟩
  have hl := along (R.dp_continuous h β (R.iter_cont h β n))
    (s := (s,a)) ⟨hs,ha.1⟩ (x := fun j => (s,u (φ j)))
    (fun j => ⟨hs,(hu _).1⟩) (tendsto_const_nhds.prodMk_nhds hlim)
  refine le_of_tendsto hl ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
  refine le_trans ?_ ((he (φ j)).ge.trans (R.iter_le hh hβ hs _))
  exact add_le_add_right (mul_le_mul_of_nonneg_left (integral_mono_ae
    (R.next_integrable (R.iter_cont h β n) hs (hu _).1)
    (R.next_integrable (R.iter_cont h β (φ j)) hs (hu _).1)
    (R.day_ae.mono fun _ hd => R.iter_mono hh hβ.1 (R.next_reduced hs (hu _).1 hd) hj)) hβ.1) _

theorem infinite_stage (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) :
    R.Stage (L := L) h β (R.infiniteValue h β) (R.infiniteValue h β) := by
  refine ⟨(R.infinite_test hh hβ).int,fun _ hs _ ha => R.infinite_le hh hβ hs ha,fun s hs => ?_⟩
  obtain ⟨a,ha,he⟩ := R.infinite_eq hh hβ hs
  exact ⟨a,ha.1,he⟩

theorem infinite_policy (L : ℕ+) (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) :
    ∃ f : R.State L → R.Action, Measurable f ∧ ∀ s, R.Reduced s →
      R.CompactChoice s (f s) ∧
      R.infiniteValue h β s = R.dp h β (R.infiniteValue h β) s (f s) := by
  obtain ⟨f,hf,he⟩ := R.measurable_choice (L := L) ((R.dp_lsc hh hβ).mono R.restricted_sub)
  refine ⟨f,hf,fun s hs => ⟨(he s hs).1,le_antisymm
    (R.infinite_le hh hβ hs (he s hs).1.1) ?_⟩⟩
  obtain ⟨a,ha,he'⟩ := R.infinite_eq hh hβ hs
  exact ((he s hs).2 _ ha).trans he'.ge

theorem zero_reduced (L : ℕ+) : R.Reduced (0:R.State L) :=
  ⟨⟨by simp [front],fun _ _ _ => le_rfl⟩,le_rfl⟩

theorem infinite_glb (L : ℕ+) (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) :
    ∃ m : ℝ, IsGLB (R.infiniteValue (L := L) h β '' {s | R.Reduced s}) m ∧ 0 ≤ m := by
  have hn : (R.infiniteValue (L := L) h β '' {s | R.Reduced s}).Nonempty :=
    ⟨_,0,R.zero_reduced _,rfl⟩
  have hl : 0 ∈ lowerBounds (R.infiniteValue (L := L) h β '' {s | R.Reduced s}) := by
    rintro _ ⟨s,hs,rfl⟩
    exact R.infinite_nonneg hh hβ hs
  have hs := isGLB_csInf hn ⟨0,hl⟩
  exact ⟨_,hs,hs.2 hl⟩

end OWMR.Retail
