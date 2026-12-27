module

public import Solution.ListSequence

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {ν : ℕ → Measure (R.Pair L)} {μ : Measure (R.Pair L)}

theorem WeakTo.support_closed {Y : Type} [TopologicalSpace Y] {y : ℕ → Y} {b : Y}
    (h : R.WeakTo ν μ) (hy : Tendsto y atTop (𝓝 b)) {G : Set (R.Pair L × Y)} (hG : IsClosed G)
    (he : ∀ᶠ k in atTop, ∀ᵐ q ∂ν k, (q,y k) ∈ G) {q : R.Pair L} (hq : q ∈ μ.support) :
    (q,b) ∈ G := by
  by_contra hn
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hG.isOpen_compl.mem_nhds hn)
  obtain ⟨O,hO,ho,hqO⟩ := mem_nhds_iff.mp hU
  have hm := (Measure.mem_support_iff_forall q).mp hq O (ho.mem_nhds hqO)
  obtain ⟨k,⟨hk,hv⟩,hp⟩ :=
    ((he.and (hy.eventually hV)).and (eventually_lt_of_lt_liminf
      (hm.trans_le (h.open_le ho)))).exists
  refine hp.ne' (measure_mono_null ?_ (ae_iff.mp hk))
  intro x hx hx'
  exact hUV (show (x,y k) ∈ U ×ˢ V from ⟨hO hx,hv⟩) hx'

theorem pad_list {J : ℕ} {s : Finset ℝ} (hs : s.card ≤ J) :
    ∃ p : Fin J → ℝ, (s : Set ℝ) ⊆ range p := by
  let p : Fin J → ℝ := fun i => if hi : i.val < s.card then
    (s.equivFin.symm ⟨i.val,hi⟩).val else 0
  refine ⟨p,fun x hx => ?_⟩
  let i := s.equivFin ⟨x,hx⟩
  refine ⟨i.castLE hs,?_⟩
  dsimp only [p,Fin.val_castLE]
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨x,hx⟩)

theorem finite_part {J : ℕ} (u : Fin J → EReal) :
    ∃ S : Finset ℝ, (∀ a : ℝ, a ∈ S ↔ (a:EReal) ∈ range u) ∧ S.card ≤ J := by
  classical
  let T := Finset.univ.image u
  let S := T.preimage Real.toEReal EReal.coe_injective.injOn
  refine ⟨S,?_,le_trans ?_ (show T.card ≤ J by simpa using
    (Finset.card_image_le (f := u) (s := Finset.univ)))⟩
  · simp [S,T,mem_range]
  · exact Finset.card_le_card_of_injOn Real.toEReal (fun _ hx => Finset.mem_preimage.mp hx)
      EReal.coe_injective.injOn

variable (R)

def extendedList (L : ℕ+) (J : ℕ) : Set (R.Pair L × (Fin J → EReal)) :=
  {x | R.order x.1.1 x.1.2 ≤ 0 ∨ ∃ i, (x.1.2.2 : EReal) = x.2 i}

theorem closed_extendedList (L : ℕ+) (J : ℕ) : IsClosed (R.extendedList L J) := by
  unfold extendedList
  rw [ofPred_or, ofPred_exists]
  refine (isClosed_le (R.cont_order.comp continuous_fst) continuous_const).union
    (isClosed_iUnion_of_finite fun i => isClosed_eq ?_ (by fun_prop))
  exact continuous_iff_continuousAt.mpr fun x => EReal.tendsto_coe.mpr
    (continuous_fst.snd.snd.continuousAt.tendsto)

theorem escapingLevels_proof : R.escapingLevelsGoal := by
  intro L J _ ν μ hw P hp he
  choose a ha using fun k => pad_list (hp k)
  let y := fun k i => (a k i : EReal)
  obtain ⟨u,_,j,hj,hu⟩ := isCompact_univ.tendsto_subseq (x := y) fun k => mem_univ _
  obtain ⟨S,hS,hJ⟩ := finite_part u
  refine ⟨j,a ∘ j,u,S,hj,fun k => ha (j k),hu,hS,hJ,fun q hq hpos => ?_⟩
  have hg : ∀ᶠ k in atTop, ∀ᵐ x ∂ν k, (x,y k) ∈ R.extendedList L J := by
    filter_upwards [he] with k hk
    filter_upwards [hk] with x hx
    rcases le_or_gt (R.order x.1 x.2) 0 with h|h
    · exact Or.inl h
    obtain ⟨i,hi⟩ := ha k (hx h)
    exact Or.inr ⟨i,congrArg Real.toEReal hi.symm⟩
  obtain ⟨i,hi⟩ := ((hw.subseq hj.tendsto_atTop).support_closed hu (R.closed_extendedList L J)
    (hj.tendsto_atTop.eventually hg) hq).resolve_left hpos.not_ge
  exact (hS _).mpr ⟨i,hi.symm⟩

end OWMR.Retail
