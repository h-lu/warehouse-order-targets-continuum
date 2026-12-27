module

public import Solution.WeightedDelay

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {s y : R.State L} {π : R.Plan L z}
  {B C : ℝ} {τ : z.Ω × (ℕ → R.Vec) → ℕ}

theorem shadow_at (hπ : R.Follows R.Reduced R.Allowed s π)
    (hs : ∀ i, s.1 i ≤ C) (hb : R.back s ≤ C)
    (hy : R.Reduced y) (hB : ‖y‖ ≤ B) (ht : R.EntryDate z τ)
    (hE : ∀ᵐ ω ∂R.experiment z, ∀ i, C+B ≤ R.cumulative ω.2 (τ ω) i) :
    ∃ ρ : R.Plan L z, R.Follows R.Reduced R.Allowed y ρ ∧
      ∀ᵐ ω ∂R.experiment z, R.Shadows ω.2 (τ ω)
        (R.path s π (R.delayed z (τ ω) ω)) (R.path y ρ ω) := by
  obtain ⟨ρ,hr⟩ := R.paste_entry (L := L) ht (R.idle y) (R.copyChoice s y π)
    (R.idle_adapted y) (R.copy_adapted s y π)
  have hx := (R.restart_law ht).quasiMeasurePreserving.ae hπ
  suffices hp : ∀ᵐ ω ∂R.experiment z, R.Shadows ω.2 (τ ω)
      (R.path s π (R.delayed z (τ ω) ω)) (R.path y ρ ω) by
    refine ⟨ρ,?_,hp⟩
    filter_upwards [hp,hx] with ω hw hω t
    exact hw.reduced hy (fun j => (hω j).2) t
  filter_upwards [R.experiment_ae z,hE,hr,hx] with ω hd hw hu hω
  have ha := hu y
  refine ⟨hd,fun j => (hω j).2.1,R.path_step _ _ _,R.path_step y ρ ω,hy.1,?_,?_,?_,?_,?_,?_⟩
  · intro i
    change s.1 i ≤ y.1 i + R.cumulative ω.2 (τ ω) i
    have := (norm_nonneg _).trans hB
    have hl : 0 ≤ y.1 i := hy.2 i
    linarith [hs i,hw i]
  · obtain ⟨i⟩ := R.index_exists
    rw [R.path_zero,R.path_zero]
    have hl := (abs_le.mp ((R.back_norm y).trans ((norm_snd_le _).trans hB))).1
    linarith [(hw i).trans (R.coord_le_sum (R.cum_nonneg hd _) i)]
  · intro t ht'
    rcases lt_or_ge t (τ ω) with h|h
    · rw [ha.1 t h]; rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ha.2,copyChoice]
    simp only [ite_eq_left (show j < (L:ℕ) by omega)]
    rfl
  · intro t ht'
    rw [ha.1 t ht']; rfl
  · intro j
    rw [ha.2]; rfl
  · intro j hj
    rw [ha.2,copyChoice]
    simp only [ite_eq_right (not_lt.mpr hj)]

theorem shadow_estimate (L : ℕ+) (B C : ℝ) (z : Seed) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : ℝ), h ∈ R.rates → ∀ β ∈ Ico (0:ℝ) 1,
      ∀ s : R.State L, (∀ i, s.1 i ≤ C) → R.back s ≤ C →
      ∀ π : R.Plan L z, R.Follows R.Reduced R.Allowed s π →
      ∀ y : R.State L, R.Reduced y → ‖y‖ ≤ B →
        ENNReal.ofReal (R.infiniteValue h β y) ≤ R.discounted h β s π + ENNReal.ofReal K := by
  obtain ⟨τ,ht,hE⟩ := R.fill_date z (C+B) 0
  let d := fun ω => ((τ ω:ℝ)+(L:ℕ)) * (R.costCeiling B +
        R.waitSlope R.Hmin * ((τ ω:ℝ)+(L:ℕ)))
  have hi : Integrable d (R.experiment z) := ht.1.delay_integrable _ _ _
  have hm : Measurable (fun ω => ENNReal.ofReal (d ω)) := by
    have := ht.1.1; unfold d; fun_prop
  let k := ∫⁻ ω, ENNReal.ofReal (d ω) ∂R.experiment z
  have hfin : k ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm d) hi.2)
  refine ⟨k.toReal,ENNReal.toReal_nonneg,?_⟩
  intro h hh β hβ s hs hb π hπ y hy hB
  obtain ⟨ρ,hρ,hw⟩ := R.shadow_at hπ hs hb hy hB ht
    (hE.mono fun _ he => ((he _).mp le_rfl).2)
  let F := fun ω => ∑' t, ENNReal.ofReal (β^t * R.cost h (R.path s π ω t).1 (R.path s π ω t).2)
  have hf : Measurable F := Measurable.tsum fun t =>
    (measurable_const.mul ((R.cont_cost h).measurable.comp (R.measurable_path s π t))).ennreal_ofReal
  have he : R.discounted h β s π = ∫⁻ ω, F (R.delayed z (τ ω) ω) ∂R.experiment z :=
    ((R.restart_law ht).lintegral_comp hf).symm
  refine (R.discount_lower hh hβ hy hρ).trans ?_
  rw [he,ENNReal.ofReal_toReal hfin]
  exact (lintegral_mono_ae (hw.mono fun _ hp => hp.discount_bound hh hβ hy hB)).trans_eq
    (lintegral_add_right _ hm)

end OWMR.Retail
