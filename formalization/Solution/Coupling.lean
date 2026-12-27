module

public import Solution.PairSeed

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

@[fun_prop] theorem measurable_one : Measurable (R.one (L := L)) := by unfold one; fun_prop
@[fun_prop] theorem measurable_two : Measurable (R.twoPlans (L := L)) := by unfold twoPlans; fun_prop

theorem common_demands {Q V : Measure (R.Process L)} (hQ : R.Lawful Q) (hV : R.Lawful V) :
    ∃ W : Measure (R.Joint L), R.Fresh W ∧ W.map R.one = Q ∧ W.map R.twoPlans = V := by
  obtain ⟨z,f,hf,hq⟩ := R.seeded_law hQ
  obtain ⟨w,g,hg,hv⟩ := R.seeded_law hV
  let r := tapeSeed (z.law.prod w.law)
  let m : r.Ω × (ℕ → R.Vec) → z.Ω × (ℕ → R.Vec) := fun u => (u.1.1,u.2)
  let n : r.Ω × (ℕ → R.Vec) → w.Ω × (ℕ → R.Vec) := fun u => (u.1.2,u.2)
  have hm : MeasurePreserving m (R.experiment r) (R.experiment z) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  have hn : MeasurePreserving n (R.experiment r) (R.experiment w) :=
    measurePreserving_snd.prod (MeasurePreserving.id _)
  let F := fun u t => (f (m u) t,g (n u) t)
  have hF t : Measurable[R.info r t] (fun u => F u t) :=
    (R.lift_adapted (w := r) (hf t) measurable_fst).prodMk
      (R.lift_adapted (w := r) (hg t) measurable_snd)
  refine ⟨_,R.adapted_fresh hF,?_,?_⟩
  · rw [Measure.map_map R.measurable_one (R.record_map hF)]
    exact ((show MeasurePreserving (fun ω t => (f ω t,ω.2 t)) (R.experiment z) Q from
      ⟨R.record_map hf,hq⟩).comp hm).map_eq
  · rw [Measure.map_map R.measurable_two (R.record_map hF)]
    exact ((show MeasurePreserving (fun ω t => (g ω t,ω.2 t)) (R.experiment w) V from
      ⟨R.record_map hg,hv⟩).comp hn).map_eq

theorem coupling_proof : R.couplingGoal := by
  intro L μ ν hμ hν
  obtain ⟨Q,_,_,_,hq,_⟩ := (R.stationary_proof _ _ hμ).1
  obtain ⟨V,_,_,_,hv,_⟩ := (R.stationary_proof _ _ hν).1
  obtain ⟨W,hf,h₁,h₂⟩ := R.common_demands hq.1 hv.1
  rw [← h₁] at hq
  rw [← h₂] at hv
  exact ⟨W,⟨hf,hq.1,hv.1⟩,hq,hv⟩

end OWMR.Retail
