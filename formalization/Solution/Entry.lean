module

public import Solution.Geometric

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {z : Seed}

theorem filled_eventually (z : Seed) (c : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂R.experiment z, ∃ t, ω ∈ R.filled z c m t := by
  obtain ⟨k,θ,_,ht,hb⟩ := R.geometric c m
  have h := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 ht.2)
  rw [ENNReal.ofReal_zero] at h
  apply ae_iff.mpr
  apply le_antisymm _ bot_le
  refine ge_of_tendsto h (Eventually.of_forall fun n => le_trans (measure_mono ?_) (hb z n))
  exact fun ω hω he => hω ⟨_,he⟩

theorem entry_date (P : ℕ → Set (z.Ω × (ℕ → R.Vec)))
    (hm : ∀ t, MeasurableSet[R.info z t] (P t))
    (hmono : ∀ᵐ ω ∂R.experiment z, ∀ t u, t ≤ u → ω ∈ P t → ω ∈ P u)
    (c : ℝ) (m : ℕ)
    (hd : ∀ᵐ ω ∂R.experiment z, ∀ t, ω ∈ R.filled z c m t → ω ∈ P t) :
    ∃ τ, R.EntryDate z τ ∧ ∀ᵐ ω ∂R.experiment z, ∀ t, τ ω ≤ t ↔ ω ∈ P t := by
  classical
  let H := ⋃ t, P t
  have hH : MeasurableSet H := MeasurableSet.iUnion fun t => R.info_le z t _ (hm t)
  have ha : ∀ᵐ ω ∂R.experiment z, ω ∈ H := by
    filter_upwards [R.filled_eventually z c m, hd] with ω hω hd'
    obtain ⟨t,ht⟩ := hω
    exact mem_iUnion.mpr ⟨t,hd' t ht⟩
  let pred := fun ω t => ω ∈ P t ∨ ω ∉ H
  have hex (ω) : ∃ t, pred ω t := by
    by_cases h : ω ∈ H
    · obtain ⟨t,ht⟩ := mem_iUnion.mp h
      exact ⟨t,Or.inl ht⟩
    · exact ⟨0,Or.inr h⟩
  let τ := fun ω => Nat.find (hex ω)
  have ht : Measurable τ := measurable_find hex fun t =>
    (R.info_le z t _ (hm t)).union hH.compl
  have he : ∀ᵐ ω ∂R.experiment z, ∀ t, τ ω ≤ t ↔ ω ∈ P t := by
    filter_upwards [ha,hmono] with ω hω hmon
    exact fun t => ⟨fun h => hmon _ _ h ((Nat.find_spec (hex ω)).resolve_right (not_not.mpr hω)),
      fun h => Nat.find_min' (hex ω) (Or.inl h)⟩
  refine ⟨τ,⟨⟨ht,?_⟩,?_⟩,he⟩
  · obtain ⟨k,θ,hk,hθ,hb⟩ := R.geometric c m
    refine ⟨k,θ,hk,hθ,fun n => le_trans (measure_mono_ae ?_) (hb z n)⟩
    filter_upwards [hd,he] with ω hω he'
    exact fun hh ha => (not_le.mpr hh) ((he' _).mpr (hω _ ha))
  · intro t
    let s := ⋃ i : Fin t, P i.val
    have hs : MeasurableSet[R.info z t] s := MeasurableSet.iUnion fun i =>
      R.info_mono z i.isLt.le _ (hm _)
    refine ⟨P t ∩ sᶜ, (hm _).inter hs.compl, ?_⟩
    filter_upwards [he] with ω hω
    refine ⟨fun h => ⟨(hω t).mp h.le,fun h' => ?_⟩, fun h => ?_⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h'
      exact i.isLt.not_ge (h ▸ (hω i).mpr hi)
    · have hh := (hω _).mpr h.1
      exact le_antisymm hh (le_of_not_gt fun h' =>
        h.2 (mem_iUnion.mpr ⟨⟨_,h'⟩,(hω _).mp le_rfl⟩))

end OWMR.Retail
