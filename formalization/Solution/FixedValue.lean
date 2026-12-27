module

public import Solution.FixedLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {h a c g : ℝ} {V : R.State L → ℝ}

theorem gain_plan (hh : h ∈ R.rates) (hg : R.Gain L h g) {z : Seed} {π : R.Plan L z}
    (hπ : R.Follows R.Reduced R.Allowed s π) :
    ENNReal.ofReal g ≤ lowerAverage (R.planTotal h s π) := by
  obtain ⟨u,_,_,_,_,_,hv⟩ := R.value_proof.2 L {h} (.inl ⟨_,hh,rfl⟩)
  have H := (hv h rfl).2
  have he := (hg.2 _ (R.zero_valid L)).symm.trans (H.1.2 _ (R.zero_valid L))
  rw [he]
  have hl := H.2.2.2.1 (fun _ => R.induced s π) id (fun _ => R.induced_lawful hπ) tendsto_id
  simpa only [lowerAverage,R.plan_sum,processCost,id_eq] using hl

theorem FixedValue.attain {R : Retail} {s : R.State L} {V : R.State L → ℝ}
    (H : R.FixedValue h a c V) (hh : h ∈ R.rates) (ha : a ≤ 0)
    (hs : s ∈ R.fixedSet L a) {f : R.State L → R.Vec} (hf : R.FixedSelector h a c V f) :
    ∃ (z : Seed) (π : R.Plan L z), R.Uses s π (fun x => (f x,a)) ∧
      R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π ∧
      Tendsto (fun t : ℕ => R.planTotal h s π t / (t:ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal c)) := by
  obtain ⟨π,hu⟩ := R.uses_exists (hf.1.prodMk (measurable_const (a := a))) s trivialSeed
  have hπ := R.follows_fixed ha hs (f := f) (fun _ hx => (hf.2 _ hx).1) hu
  exact ⟨_,π,hu,hπ,H.average hh ha hπ hs hf hu⟩

theorem fixedValue_proof : R.fixedValueGoal := by
  intro L h hh a ha
  refine ⟨fun _ hs _ hv _ hd => R.fixed_next ha.2.le hs hv hd,R.fixed_solution hh ha,
    fun c V H => ⟨?_,fun s hs => ⟨fun _ => H.attain hh ha.2.le hs,
      fun _ _ => H.lower hh ha.2.le⟩,fun _ => H.invariant hh ha.2.le⟩⟩
  intro g hg
  obtain ⟨f,hf⟩ := H.2.2.2.2.1
  obtain ⟨z,π,_,hπ,ht⟩ := H.attain hh ha.2.le (R.fixed_zero ha.2.le L) hf
  exact (ENNReal.ofReal_le_ofReal_iff H.2.1).mp
    ((R.gain_plan hh hg (R.fixed_follows hπ)).trans_eq ht.liminf_eq)

end OWMR.Retail
