module

public import Solution.BadDates

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h : ℝ} {ξ : R.Stock L}

theorem physicalOccupation_proof : R.physicalOccupationGoal := by
  intro L h hh ξ hξ z π ρ T c hc hp hT ht H Q occ
  have hq (k) : R.CappedLaw (Q k) ∧ R.processCost h (Q k) = R.M h ξ (ρ k) :=
    R.transformed_capped h hξ (hp k).2.1
  have hH : Tendsto H atTop atTop := (tendsto_sub_atTop_nat R.longest).comp hT
  have hg := R.clipped_outside hξ (fun k => (hp k).2) hH
  refine ⟨hq,hg,?_⟩
  let X := fun k => R.N h ξ (π k) (T k)
  let Y := fun k => R.processCost h (Q k) (H k) / (H k : ℝ≥0∞)
  have hm : ∀ᶠ k in atTop, Y k ≤ X k / (H k : ℝ≥0∞) := by
    filter_upwards [hT.eventually (eventually_ge_atTop R.longest)] with k hk
    unfold Y X
    rw [(hq k).2]
    exact ENNReal.div_le_div_right (((hp k).2.2.2 (H k)).trans
      (R.sandwich hh (hp k).1 hk).1) _
  have he : Tendsto (fun k => X k / (H k : ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal c)) :=
    tendsto_trim hT R.longest (f := X) ht
  have hb : ∃ K : ℝ, ∀ᶠ k in atTop, Y k ≤ ENNReal.ofReal K :=
    ⟨c+1, (hm.and (he.eventually (gt_mem_nhds
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < c+1)).mpr (by linarith))))).mono
        fun _ hu => hu.1.trans hu.2.le⟩
  obtain ⟨_,_,j,μ,hj,hw,hf,hcost⟩ :=
    R.occupation_proof L h hh Q H hH (fun k => (hq k).1) hb hg
  exact ⟨j,μ,hj,hw,hf,hcost.trans ((liminf_le_liminf hm).trans_eq he.liminf_eq)⟩

theorem no_bad {Q : Measure (R.Process L)} (hQ : R.Lawful Q) (H : ℕ) :
    R.occupation H Q (R.graph L)ᶜ = 0 := by
  rw [R.occ_apply]
  have he (t) : R.marginal Q t (R.graph L)ᶜ = 0 :=
    ae_iff.mp ((ae_map_iff (measurable_pi_apply t).fst.aemeasurable
      (show MeasurableSet (R.graph L) from (R.closed_reduced_graph L).measurableSet)).mpr
        (hQ.2.mono fun _ h => ⟨(h t).1,(h t).2.1⟩))
  simp [he]

theorem lawful_capped {Q : Measure (R.Process L)} (hQ : R.Lawful Q) : R.CappedLaw Q :=
  ⟨R.lawful_free hQ,hQ.2.mono fun _ h t => (h t).2.1.1.2⟩

end OWMR.Retail
