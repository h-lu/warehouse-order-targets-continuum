module

public import Solution.Ready

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z w : Seed} {Q : Measure (R.Process L)}

def tapeSeed {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] : Seed where
  Ω := Ω
  law := μ

theorem seeded_law (hQ : R.Lawful Q) :
    ∃ (z : Seed) (f : z.Ω × (ℕ → R.Vec) → ℕ → R.Pair L),
      (∀ t, Measurable[R.info z t] (fun ω => f ω t)) ∧
        (R.experiment z).map (fun ω t => (f ω t,ω.2 t)) = Q := by
  obtain ⟨hp,_,w,π,_,he⟩ := R.realize_reduced hQ
  let z := tapeSeed ((R.initialLaw Q).prod w.law)
  let m : z.Ω × (ℕ → R.Vec) → R.Inputs (R.State L) w := fun u => (u.1.1,u.1.2,u.2)
  have hm : MeasurePreserving m (R.experiment z) ((R.initialLaw Q).prod (R.experiment w)) :=
    measurePreserving_prodAssoc _ _ _
  let f := fun u t => (R.trajectory R.nextState π (m u) t).1
  have ht := R.measurable_trajectory (step := R.nextState) R.cont_nextState.measurable π
  refine ⟨z,f,fun t => ?_,?_⟩
  · have hu : Measurable[R.info z t] (fun u =>
        R.completeInput (S := R.State L) w (u.1.1,R.prior w t (u.1.2,u.2))) :=
      (R.measurable_completeInput w t).comp ((R.seed_adapted z t).fst.prodMk
        ((R.seed_adapted z t).snd.prodMk (R.prior_adapted z t).snd))
    have hv := ((R.measurable_seen t).comp (ht.comp hu)).snd
    convert hv using 1
    exact funext fun u => (congrArg Prod.snd (R.completed_seen R.nextState π t (m u))).symm
  · exact ((show MeasurePreserving _ _ (R.ensemble (R.initialLaw Q) π) from
      MeasurePreserving.comp (f := m)
        (show MeasurePreserving (R.trajectory R.nextState π) _
          (R.ensemble (R.initialLaw Q) π) from ⟨ht,rfl⟩) hm).map_eq).trans he

theorem lift_adapted {B : Type} [MeasurableSpace B] [Nonempty B] [StandardBorelSpace B]
    {f : z.Ω × (ℕ → R.Vec) → B} {t : ℕ} (hf : Measurable[R.info z t] f)
    {g : w.Ω → z.Ω} (hg : Measurable g) :
    Measurable[R.info w t] (fun u => f (g u.1,u.2)) := by
  obtain ⟨b,hb,he⟩ := hf.exists_eq_measurable_comp
  rw [he]
  exact hb.comp ((hg.comp (R.seed_adapted w t)).prodMk (R.prior_adapted w t).snd)

end OWMR.Retail
