module

public import Solution.WordDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


variable (R : Retail) {L : ℕ+} {B : Type} [MeasurableSpace B]

theorem stream_adapted (z : Seed) {f : (ℕ → R.Vec) → B} (hf : Measurable f) {t : ℕ}
    (ha : ∀ D E, (∀ j < t, D j = E j) → f D = f E) :
    Measurable[R.info z t] (fun ω => f ω.2) := by
  let g : (z.Ω × (Fin t → R.Vec)) → ℕ → R.Vec :=
    fun v j => if hj : j < t then v.2 ⟨j,hj⟩ else 0
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro j
    unfold g
    split <;> fun_prop
  have he : (fun ω : z.Ω × (ℕ → R.Vec) => f ω.2) = (f ∘ g) ∘ R.prior z t := by
    funext ω
    exact ha _ _ (fun j hj => by simp [g,prior,hj])
  rw [he]
  exact (hf.comp hg).comp (R.prior_adapted _ _)

theorem stream_fresh {f : (ℕ → R.Vec) → ℕ → B} (hm : ∀ t, Measurable (fun D => f D t))
    (ha : ∀ t D E, (∀ j < t, D j = E j) → f D t = f E t) :
    R.Fresh (R.stream.map fun D t => (f D t,D t)) := by
  have hs : MeasurePreserving Prod.snd (R.experiment trivialSeed) R.stream := measurePreserving_snd
  have he := R.adapted_fresh (z := trivialSeed) (f := fun ω t => f ω.2 t) (fun t =>
    R.stream_adapted _ (hm t) (ha t))
  have hp : Measurable (fun D t => (f D t,D t)) :=
    Measurable.of_eval fun t => (hm t).prodMk (measurable_pi_apply t)
  rw [← hs.map_eq,Measure.map_map hp measurable_snd]
  exact he

theorem stream_run {F : (ℕ → R.Vec) → R.Process L}
    (hm : ∀ t, Measurable (fun D => (F D t).1))
    (ha : ∀ t D E, (∀ j < t, D j = E j) → (F D t).1 = (F E t).1)
    (hd : ∀ D t, (F D t).2 = D t)
    (hp : ∀ᵐ D ∂R.stream, R.ReducedRun (fun t => (F D t).1) D) : R.RunLaw R.stream F := by
  have he : (fun D t => ((F D t).1,D t)) = F := by funext D t; rw [← hd D t]
  have hme : Measurable F := he ▸
    (show Measurable (fun D t => ((F D t).1,D t)) from
      Measurable.of_eval fun t => (hm t).prodMk (measurable_pi_apply t))
  have hf := R.stream_fresh (f := fun D t => (F D t).1) hm ha
  rw [he] at hf
  refine ⟨hme,hf,ae_all_iff.mpr fun t => (ae_map_iff hme.aemeasurable ?_).mpr ?_⟩
  · exact ((R.closed_reduced L).measurableSet.preimage (measurable_pi_apply t).fst.fst).inter
      (((R.closed_allowed L).measurableSet.preimage (measurable_pi_apply t).fst).inter
        (measurableSet_eq_fun (measurable_pi_apply (t+1)).fst.fst
          (R.cont_nextState.measurable.comp (measurable_pi_apply t))))
  filter_upwards [hp] with D hD
  exact ⟨hD.reduced t,hD.allowed t,by rw [hd]; exact hD.step t⟩

end OWMR.Retail
