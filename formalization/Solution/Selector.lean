module

public import Solution.Objective

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [ProperSpace Y]
  {G : Set (X × Y)} {F : X × Y → ℝ}

def bestAt (G : Set (X × Y)) (F : X × Y → ℝ) (s : X) : Set Y :=
  {a | (s,a) ∈ G ∧ ∀ b, (s,b) ∈ G → F (s,a) ≤ F (s,b)}

namespace RegularObjective
variable (H : RegularObjective G F)
include H

theorem best_closed (s : X) : IsClosed (bestAt G F s) := by
  have he : bestAt G F s = {a | (s,a) ∈ G} ∩
      ⋂ b, ⋂ (_ : (s,b) ∈ G), (fun a => (s,a)) ⁻¹' (G ∩ F ⁻¹' Iic (F (s,b))) := by
    ext a
    simp only [bestAt,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage,mem_Iic]
    exact ⟨fun h => ⟨h.1,fun b hb => ⟨h.1,h.2 b hb⟩⟩,
      fun h => ⟨h.1,fun b hb => (h.2 b hb).2⟩⟩
  rw [he]
  exact (H.compact s).isClosed.inter (isClosed_iInter fun b => isClosed_iInter fun _ =>
    (H.level _).preimage (continuous_const.prodMk continuous_id))

theorem best_test {C : Set Y} (hC : IsClosed C) (s : X) :
    (bestAt G F s ∩ C).Nonempty ↔
      (∃ a, (s,a) ∈ G ∧ a ∈ C) ∧
      ∀ q : ℚ, (∃ a, (s,a) ∈ G ∧ F (s,a) ≤ (q:ℝ)) →
        ∃ a, ((s,a) ∈ G ∧ F (s,a) ≤ (q:ℝ)) ∧ a ∈ C := by
  constructor
  · rintro ⟨a,⟨ha,hm⟩,hc⟩
    refine ⟨⟨_,ha,hc⟩,fun q ⟨b,hb,hq⟩ => ⟨a,⟨ha,(hm b hb).trans hq⟩,hc⟩⟩
  · rintro ⟨hne,h⟩
    obtain ⟨a,⟨ha,hc⟩,hm⟩ := H.min_closed hC hne
    refine ⟨a,⟨ha,fun b hb => ?_⟩,hc⟩
    by_contra! ht
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ht
    obtain ⟨d,⟨hd,hf⟩,hd'⟩ := h q ⟨_,hb,hq.le⟩
    exact hq'.not_ge ((hm d hd hd').trans hf)

theorem best_measurable [MeasurableSpace X] [BorelSpace X] {C : Set Y} (hC : IsClosed C) :
    MeasurableSet {x | (bestAt G F x ∩ C).Nonempty} := by
  have hc := hC.preimage (continuous_snd (X := X))
  simp_rw [H.best_test hC]
  rw [ofPred_and,ofPred_forall]
  refine (H.projection (H.closed.inter hc) inter_subset_left).measurableSet.inter
    (MeasurableSet.iInter fun q => ?_)
  exact (H.projection (H.level q) inter_subset_left).measurableSet.imp
    (H.projection ((H.level q).inter hc) (fun _ h => h.1.1)).measurableSet

omit H [ProperSpace Y] in
theorem from_bounds (hc : IsClosed G) (hl : LowerSemicontinuousOn F G)
    (hb : ∀ B : ℝ, ∃ K : ℝ, ∀ sa ∈ G, ‖sa.1‖ ≤ B → ‖sa.2‖ ≤ K) :
    RegularObjective G F := by
  refine ⟨hc,hl,fun S hS => ?_⟩
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨K,hK⟩ := hb B
  exact ⟨K,fun s hs a ha => hK _ ha (hB s hs)⟩

end RegularObjective

theorem selector_proof (R : Retail) : R.selectorGoal := by
  classical
  intro L G F hc hl hb hne
  have H := RegularObjective.from_bounds hc hl hb
  let K := fun s => if R.Reduced s then bestAt G F s else ({0} : Set R.Action)
  have hK (s) : (K s).Nonempty := by
    unfold K
    split
    · exact H.minimum (hne _ ‹_›)
    · exact singleton_nonempty _
  have hC (s) : IsClosed (K s) := by
    unfold K
    split
    · exact H.best_closed _
    · exact isClosed_singleton
  have hm (C : Set R.Action) (h : IsClosed C) : MeasurableSet {s | (K s ∩ C).Nonempty} := by
    have he : {s | (K s ∩ C).Nonempty} =
        ({s | R.Reduced s} ∩ {s | (bestAt G F s ∩ C).Nonempty}) ∪
        ({s | R.Reduced s}ᶜ ∩ {s : R.State L | (({0} : Set R.Action) ∩ C).Nonempty}) := by
      ext s
      by_cases hs : R.Reduced s <;> simp [K,hs]
    rw [he]
    exact ((R.closed_reduced L).measurableSet.inter (H.best_measurable h)).union
      ((R.closed_reduced L).measurableSet.compl.inter (MeasurableSet.const _))
  obtain ⟨f,hf,hs⟩ := select_closed K hK hC hm
  exact ⟨f,hf,fun s he => by simpa only [K,ite_eq_left he,bestAt,mem_ofPred_eq] using hs s⟩

end OWMR.Retail
