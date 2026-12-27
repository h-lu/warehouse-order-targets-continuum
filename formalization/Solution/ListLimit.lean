module

public import Solution.Escape

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h : ℝ} {ξ : R.Stock L} {z : Seed} {π : R.Policy L z}
  {S : Finset ℝ} {μ : Measure (R.Pair L)}

theorem occ_ae {Q : Measure (R.Process L)} {P : R.Pair L → Prop}
    (hP : ∀ t, ∀ᵐ x ∂R.marginal Q t, P x) (H : ℕ) :
    ∀ᵐ x ∂R.occupation H Q, P x := by
  rw [ae_iff,R.occ_apply]
  simp [show ∀ j, R.marginal Q j {q | ¬P q} = 0 from fun j => ae_iff.mp (hP j)]

theorem occ_list (hπ : R.Admissible S ξ π) (h : ℝ) (H : ℕ) :
    ∀ᵐ q ∂R.occupation H (R.transformedLaw h ξ π),
      0 < R.order q.1 q.2 → q.2.2 ∈ S.image (fun p => R.U h - p) := by
  refine R.occ_ae (fun t => ?_) _
  rw [R.transformed_marginal]
  refine (ae_map_iff (R.measurable_transformed h ξ π t).aemeasurable
    ((measurableSet_lt measurable_const R.cont_order.measurable).imp
      ((Finset.measurableSet _).preimage measurable_snd.snd))).mpr ?_
  filter_upwards [hπ] with ω hω
  simp only [transformed,R.order_encode,R.encode_back]
  exact fun ho => Finset.mem_image.mpr ⟨_,(hω t).2 ho,rfl⟩

theorem finite_targets (h : ℝ) (hS : R.UsesP μ S) :
    (R.targets h μ).support ⊆ (fun p => R.U h - p) '' (S : Set ℝ) := by
  have hs := (S.finite_toSet.image (fun p => R.U h - p)).isClosed
  apply Measure.support_subset_of_isClosed hs
  apply (ae_map_iff (measurable_const.sub measurable_snd.snd).aemeasurable hs.measurableSet).mpr
  apply (ae_restrict_iff' (measurableSet_lt measurable_const R.cont_order.measurable)).mpr
  exact (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae).mono fun q hq hp =>
    ⟨q.2.2,hS q hq hp,rfl⟩

theorem listOccupation_proof : R.listOccupationGoal := by
  intro L h hh J hJ ξ hξ
  refine ⟨R.gJ_le_edge hh hJ hξ,?_⟩
  obtain ⟨hf,S,z,π,T,ha,_,ht⟩ := R.listSequence_proof L h hh J hJ ξ hξ
  obtain ⟨_,_,_,_,hc⟩ := R.clipping_proof L h hh ξ hξ
  choose ρ hρ hρ' _ using fun k => hc (S k) (z k) (π k) (ha k).2.1
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (ha k).2.2.1) tendsto_id
  let c := (R.gJ h J ξ).toReal
  have he : ENNReal.ofReal c = R.gJ h J ξ := ENNReal.ofReal_toReal hf.ne
  obtain ⟨_,_,j,μ,hj,hw,hμ,hcost⟩ := R.physicalOccupation_proof L h hh ξ hξ z π ρ T c
    ENNReal.toReal_nonneg (fun k => ⟨R.admissible_univ (ha k).2.1,hρ k⟩) hT (by rwa [he])
  let P := fun i => (S (j i)).image fun p => R.U h - p
  have hP (i) : (P i).card ≤ J := Finset.card_image_le.trans (ha (j i)).1
  obtain ⟨_,_,_,A,_,_,_,_,hA,hS⟩ := R.escapingLevels_proof L J hJ _ μ hw P hP
    (Eventually.of_forall fun i => R.occ_list (hρ' (j i)) h _)
  exact ⟨μ,A,hμ,hcost.trans_eq he,hA,hS,R.finite_targets h hS⟩

end OWMR.Retail

namespace OWMR.Tasks

theorem occupation_proof (R : Retail) : occupation R :=
  ⟨R.windowBound_proof,R.occupation_proof,R.physicalOccupation_proof,
    R.listSequence_proof,R.escapingLevels_proof,R.listOccupation_proof⟩

end OWMR.Tasks
