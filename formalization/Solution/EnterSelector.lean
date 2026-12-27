module

public import Solution.WarmCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ} {ξ : R.Stock L}
  {π : R.Policy L z} {f : R.State L → R.Action} {τ : z.Ω × (ℕ → R.Vec) → ℕ}

theorem warm_integral (hh : h ∈ R.rates) (ht : R.EntryDate z τ)
    (hp : ∀ᵐ ω ∂R.experiment z, R.WarmPath f ω.2 (τ ω) (R.transformed h ξ π ω)) :
    (∫⁻ ω, ∑ j ∈ Finset.range (τ ω + ((L:ℕ)+1)), ENNReal.ofReal
        (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2) ∂R.experiment z) < ⊤ := by
  let C := R.waitBase h 0 (R.project h ξ)
  let F := fun ω => ((τ ω:ℝ)+((L:ℕ)+1:ℕ)) * (C + R.waitSlope h * ((τ ω:ℝ)+((L:ℕ)+1:ℕ)))
  have hi : Integrable F (R.experiment z) := ht.1.delay_integrable _ _ _
  refine lt_of_le_of_lt ?_ ((lintegral_ofReal_le_lintegral_eNorm F).trans_lt hi.2)
  apply lintegral_mono_ae
  filter_upwards [hp] with ω hω
  simpa only [Nat.cast_add,F,C,R.shifted_cost,transformed,R.run_zero] using
    hω.prefix_bound hh (τ ω+((L:ℕ)+1)) rfl

theorem selectorEntry_proof : R.selectorEntryGoal := by
  intro L h hh c V P M S K H f hf
  let π : R.Policy L trivialSeed := R.prepRule h f hf.1
  have hπ : R.Safe univ π := R.prep_safe hf
  refine ⟨H.attains hh hf,trivialSeed,π,hπ,?_⟩
  intro ξ hξ
  obtain ⟨N,hn,hE⟩ := R.fill_date trivialSeed ‖R.project h ξ‖ (R.waitLength L)
  let τ := fun ω => N ω + ((L:ℕ)+1)
  have ht : R.EntryDate trivialSeed τ := hn.add _
  have hp : ∀ᵐ ω ∂R.experiment trivialSeed, R.WarmPath f ω.2 (N ω) (R.transformed h ξ π ω) :=
    (hE.and (R.experiment_ae _)).mono fun ω hω => R.warm_path hf hξ hω.2 hω.1
  have hi := R.warm_integral hh hn hp
  refine ⟨post_entry H hh hξ (R.safe_admissible hξ hπ) ht hi
    (B := (((L:ℕ):ℝ)+1)*R.total) ?_,τ,ht,hi,?_⟩
  · filter_upwards [hp] with ω hω
    refine ⟨hω.norm,fun j hj => ?_⟩
    obtain ⟨hs,ha⟩ := hω.after hf _ hj
    exact ⟨hs,ha.symm ▸ hf.2 _ hs⟩
  · filter_upwards [hp,hE] with ω hω he
    have hw := R.no_flow hω
    have hu := R.flushed (((he _).mp (le_refl (N ω))).1) hw
    dsimp only [τ]
    rw [Nat.add_sub_cancel]
    exact ⟨rfl,hw,⟨hω.valid _,hω.entry.1⟩,hω.entry.2,hu.1,hu.2,fun j hj => hω.period hj,
      hω.norm,hω.after hf⟩

end OWMR.Retail
