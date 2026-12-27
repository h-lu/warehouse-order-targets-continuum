module

public import Solution.Agreement

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {s y : R.State L} {π : R.Plan L z}

theorem uniform_wait (C : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Seed, ∃ τ : z.Ω × (ℕ → R.Vec) → ℕ,
      Measurable τ ∧ (∫⁻ ω, ((τ ω+m:ℕ) : ℝ≥0∞) ∂R.experiment z) = ENNReal.ofReal K ∧
      ∀ᵐ ω ∂R.experiment z, ∀ i, C ≤ R.cumulative ω.2 (τ ω) i := by
  obtain ⟨τ,ht,hE⟩ := R.fill_date trivialSeed C 0
  let f := fun ω => ((τ ω + m : ℕ) : ℝ)
  have hf : Integrable f (R.experiment trivialSeed) := by
    simpa [f] using (ht.1.moment 1).add (integrable_const (m:ℝ))
  have hn : ∀ᵐ ω ∂R.experiment trivialSeed, 0 ≤ f ω :=
    Eventually.of_forall fun ω => Nat.cast_nonneg _
  refine ⟨_,integral_nonneg_of_ae hn,fun z => ?_⟩
  let e : trivialSeed.Ω := ()
  have hg : MeasurePreserving (fun _ : z.Ω => e) z.law trivialSeed.law :=
    ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]; rfl⟩
  have hp : MeasurePreserving (fun ω => (e,ω.2)) (R.experiment z) (R.experiment trivialSeed) :=
    hg.prod (MeasurePreserving.id R.stream)
  refine ⟨fun ω => τ (e,ω.2),ht.1.1.comp hp.measurable,?_,
    hp.quasiMeasurePreserving.ae (hE.mono fun _ he => ((he _).mp le_rfl).2)⟩
  rw [ofReal_integral_eq_lintegral_ofReal hf hn,← hp.lintegral_comp
    (show Measurable (fun ω => ENNReal.ofReal (f ω)) by have := ht.1.1; unfold f; fun_prop)]
  exact lintegral_congr fun ω => (ENNReal.ofReal_natCast _).symm

theorem adjusted_plan (hy : R.Reduced y) (hπ : R.Follows R.Reduced R.Allowed s π) :
    ∃ ρ : R.Plan L z, R.Follows R.Reduced R.Allowed y ρ ∧
      ∀ᵐ ω ∂R.experiment z, R.Adjusted ω.2 (R.path s π ω) (R.path y ρ ω) := by
  obtain ⟨ρ,hρ⟩ := R.implement_feedback R.nextState (fun ω t => (R.path s π ω t).2)
    (fun t => (R.path_adapted s π t).snd) R.adjust R.measurable_adjust
  have he : ∀ᵐ ω ∂R.experiment z, R.Adjusted ω.2 (R.path s π ω) (R.path y ρ ω) := by
    filter_upwards [R.experiment_ae z,hπ] with ω hd hω
    exact ⟨hd,fun t => (hω t).2,hy,R.path_step _ _ _,R.path_step _ _ _,hρ _ _⟩
  exact ⟨ρ,he.mono fun ω hw => hw.feasible,he⟩

theorem boundaryComparison_proof : R.boundaryComparisonGoal := by
  intro L I hI B _
  obtain ⟨_,P,_,M,_,_,h⟩ := R.discountBounds_proof L I hI
  let K := R.pathBound L P M B
  obtain ⟨C,hC,hw⟩ := R.uniform_wait (K+B) ((L:ℕ)+1)
  let A := R.slope R.Hmin * (1+(R.n:ℝ))
  refine ⟨max (C+1) A,lt_of_lt_of_le (by linarith) (le_max_left _ _),?_⟩
  intro h₀ hh β hβ m V H s y _ hy hs hb _ z π hπ he
  obtain ⟨ρ,hρ,hr⟩ := R.adjusted_plan hy hπ
  obtain ⟨τ,ht,hT,hf⟩ := hw z
  refine ⟨ρ,fun ω => τ ω + ((L:ℕ)+1),hρ,by fun_prop,
    hT.le.trans (ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_add_of_nonneg_right zero_le_one))),?_⟩
  filter_upwards [hπ,he,hr,hf] with ω hω hv ha hc j
  have hx : R.Controlled P M ω.2 (R.path s π ω) :=
    ⟨ha.box,ha.first,fun i => (hω i).1,ha.source,fun i =>
      (h h₀ hh β hβ m V H).2.2 _ (hω i).1 _ (hω i).2 (hv i)⟩
  have hg := ha.agree hb (hx.norm hs) hc
  have had := R.adjust_spec (ha.feasible j).1 (a := (R.path s π ω j).2) (ha.source j).2
  refine ⟨?_,ha.lower _ ,?_,(ha.cost (hI.rate hh) (δ := ‖s-y‖) le_rfl j).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),fun hj => hg j (by omega)⟩
  · rw [ha.rule]; rfl
  · dsimp only
    rw [ha.rule]; exact had.2.2

end OWMR.Retail
