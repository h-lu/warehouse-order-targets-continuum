module

public import Solution.Selector

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem by_sequences {X Y : Type} [MetricSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X}
    (h : ∀ s ∈ S, ∀ x : ℕ → X, (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 s) →
      Tendsto (fun n => f (x n)) atTop (𝓝 (f s))) :
    ContinuousOn f S := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply SeqContinuous.continuous
  intro x s hx
  exact h s.val s.property (fun n => (x n).val) (fun n => (x n).property)
    ((continuous_subtype_val.tendsto s).comp hx)

theorem along {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} (h : ContinuousOn f S) {s : X} (hs : s ∈ S)
    {x : ℕ → X} (hx : ∀ n, x n ∈ S) (hl : Tendsto x atTop (𝓝 s)) :
    Tendsto (fun n => f (x n)) atTop (𝓝 (f s)) :=
  (h s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hx⟩)

variable (R : Retail) {L : ℕ+} {V : R.State L → ℝ} {s : R.State L} {a : R.Action}

theorem box_isCompact : IsCompact R.box := isCompact_Icc

theorem integrable_on_day {f : R.Vec → ℝ} (hf : ContinuousOn f R.box) : Integrable f R.day := by
  have h := hf.integrableOn_compact (μ := R.day) R.box_isCompact
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem R.day_ae] at h

theorem next_integrable (hv : ContinuousOn V {s | R.Reduced s}) (hs : R.Reduced s)
    (ha : R.Allowed s a) : Integrable (fun D => V (R.nextState s a D)) R.day :=
  R.integrable_on_day (hv.comp
    (R.cont_nextState.comp (continuous_const (y := (s,a)) |>.prodMk continuous_id)).continuousOn
      (fun _ hD => R.next_reduced hs ha hD))

theorem day_continuous {X : Type} [MetricSpace X] {K : Set X} {f : X × R.Vec → ℝ}
    (hf : ContinuousOn f (K ×ˢ R.box)) :
    ContinuousOn (fun x => ∫ D, f (x,D) ∂R.day) K := by
  refine by_sequences fun s hs x hx hl => ?_
  have hsub : insert s (range x) ⊆ K := insert_subset hs (range_subset_iff.mpr hx)
  obtain ⟨C,hC⟩ := (hl.isCompact_insert_range.prod R.box_isCompact).exists_bound_of_continuousOn
    (hf.mono (prod_mono hsub Subset.rfl))
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _)
    (fun n => R.day_ae.mono fun D hD => hC _ ⟨.inr (mem_range_self n),hD⟩)
    (R.day_ae.mono fun D hD => ?_)
  · exact (R.integrable_on_day (hf.comp
      (continuous_const (y := x n) |>.prodMk continuous_id).continuousOn
        (fun _ hD => ⟨hx n,hD⟩))).aestronglyMeasurable
  · exact along hf ⟨hs,hD⟩ (x := fun n => (x n,D)) (fun n => ⟨hx n,hD⟩)
      (hl.prodMk_nhds tendsto_const_nhds)

def domain (L : ℕ+) := {x : R.Pair L | R.Reduced x.1 ∧ R.Allowed x.1 x.2}

def restricted (L : ℕ+) := {x : R.Pair L | R.Reduced x.1 ∧ R.CompactChoice x.1 x.2}

theorem restricted_sub : R.restricted L ⊆ R.domain L := fun _ h => ⟨h.1,h.2.1⟩

theorem dp_continuous (h β : ℝ) (hv : ContinuousOn V {s | R.Reduced s}) :
    ContinuousOn (fun x : R.Pair L => R.dp h β V x.1 x.2) (R.domain L) :=
  (R.cont_cost h).continuousOn.add (continuousOn_const.mul
    (R.day_continuous (K := R.domain L) (hv.comp R.cont_nextState.continuousOn (fun _ hx =>
      R.next_reduced hx.1.1 hx.1.2 hx.2))))

theorem regular_choice {F : R.Pair L → ℝ} (hf : LowerSemicontinuousOn F (R.restricted L)) :
    RegularObjective (R.restricted L) F :=
  RegularObjective.from_bounds (R.closed_choice L) hf (fun B =>
    ⟨max B ((L:ℕ)*R.total),fun _ hx hb => (R.choice_norm hx.2).trans (max_le_max hb le_rfl)⟩)

theorem measurable_choice {F : R.Pair L → ℝ} (hf : LowerSemicontinuousOn F (R.restricted L)) :
    ∃ f : R.State L → R.Action, Measurable f ∧
      ∀ s, R.Reduced s → R.CompactChoice s (f s) ∧ ∀ a, R.CompactChoice s a → F (s,f s) ≤ F (s,a) := by
  obtain ⟨f,hm,he⟩ := R.selector_proof L _ _ (R.closed_choice L) hf (fun B =>
    ⟨max B ((L:ℕ)*R.total),fun _ hx hb => (R.choice_norm hx.2).trans (max_le_max hb le_rfl)⟩)
    (fun _ hs => ⟨_,hs,R.no_action hs⟩)
  exact ⟨f,hm,fun s hs => ⟨(he s hs).1.2,fun a ha => (he s hs).2 a ⟨hs,ha⟩⟩⟩

end OWMR.Retail
