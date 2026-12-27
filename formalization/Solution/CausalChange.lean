module

public import Solution.ListLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {B C : Type} [MeasurableSpace B] [MeasurableSpace C] {L : ℕ+}

abbrev View (B : Type) (t : ℕ) := (Fin t → B × R.Vec) × B

def fromView {t : ℕ} (v : R.View B t) : R.Tape B :=
  fun i => if h : i < t then v.1 ⟨i,h⟩ else (v.2,0)

@[fun_prop] theorem measurable_fromView (t : ℕ) :
    Measurable (R.fromView (B := B) (t := t)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < t <;> simp only [fromView,hi,↓reduceDIte] <;> fun_prop

omit [MeasurableSpace B] in
theorem fromView_seen (u : R.Tape B) (t : ℕ) :
    R.seen t (R.fromView (R.seen t u)) = R.seen t u := by
  ext j <;> simp [seen,fromView]

def PastMap (F : R.Tape B → R.Tape C) : Prop :=
  ∀ t u v, R.seen t u = R.seen t v → (F u t).1 = (F v t).1

omit [MeasurableSpace B] [MeasurableSpace C] in
theorem past_view {F : R.Tape B → R.Tape C} (hF : R.PastMap F) (hD : ∀ u t, (F u t).2 = (u t).2)
    {u v : R.Tape B} {t : ℕ} (he : R.seen t u = R.seen t v) :
    R.seen t (F u) = R.seen t (F v) := by
  have hp : ∀ i, i < t → u i = v i := fun i hi =>
    congrFun (congrArg Prod.fst he) ⟨i,hi⟩
  refine Prod.ext (funext fun j => Prod.ext (hF j.val u v ?_) ?_) (hF _ _ _ he)
  · exact Prod.ext (funext fun i => hp i.val (i.isLt.trans j.isLt))
      (congrArg Prod.fst (hp _ j.isLt))
  · simp only [seen,hD,hp _ j.isLt]

theorem fresh_map {Q : Measure (R.Tape B)} (hQ : R.Fresh Q) {F : R.Tape B → R.Tape C}
    (hm : Measurable F) (hF : R.PastMap F) (hD : ∀ u t, (F u t).2 = (u t).2) :
    R.Fresh (Q.map F) := by
  have := hQ.1
  refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩, fun t => ?_⟩
  let f := fun v : R.View B t => R.seen t (F (R.fromView v))
  have he : ∀ u, f (R.seen t u) = R.seen t (F u) :=
    fun u => R.past_view hF hD (R.fromView_seen u t)
  have h := (joint_image (g := R.seen t) (R.fresh_future hQ t)
    (show Measurable f from (R.measurable_seen t).comp (hm.comp (R.measurable_fromView t)))).map_eq
  rw [Measure.map_map (by fun_prop) hm,Measure.map_map (R.measurable_seen t) hm]
  simpa only [he,Function.comp_def,hD] using h

theorem causal_of_past {Q : Measure (R.Process L)} (hQ : R.Lawful Q)
    {F : R.Process L → R.Process L} (hm : Measurable F)
    (hF : R.PastMap F) (hD : ∀ u t, (F u t).2 = (u t).2)
    (hs : ∀ᵐ u ∂Q, ∀ j, R.Reduced (F u j).1.1 ∧ R.Allowed (F u j).1.1 (F u j).1.2 ∧
      (F u (j+1)).1.1 = R.nextState (F u j).1.1 (F u j).1.2 (F u j).2) :
    R.CausalChange Q F := by
  refine ⟨hm, ⟨R.fresh_map hQ.1 hm hF hD, ?_⟩, Eventually.of_forall hD, fun t =>
    ⟨fun v => (F (R.fromView v) t).1, by fun_prop, Eventually.of_forall fun u =>
      (hF _ _ _ (R.fromView_seen u t)).symm⟩⟩
  rw [ae_all_iff]
  intro t
  apply (ae_map_iff hm.aemeasurable ?_).mpr (hs.mono fun _ hu => hu t)
  exact ((R.closed_reduced L).measurableSet.preimage (measurable_pi_apply t).fst.fst).inter
    (((R.closed_allowed L).measurableSet.preimage (measurable_pi_apply t).fst).inter
    (measurableSet_eq_fun (measurable_pi_apply (t+1)).fst.fst
      (R.cont_nextState.measurable.comp (measurable_pi_apply t))))

end OWMR.Retail
