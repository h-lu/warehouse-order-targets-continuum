module

public import Solution.Adapted

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {z : Seed} {B : Type} [MeasurableSpace B]

@[fun_prop] theorem measurable_seen (t : ℕ) : Measurable (R.seen (B := B) t) := by
  unfold seen
  fun_prop

theorem record_map {f : z.Ω × (ℕ → R.Vec) → ℕ → B}
    (hf : ∀ t, Measurable[R.info z t] (fun ω => f ω t)) :
    Measurable (fun ω t => (f ω t,ω.2 t)) :=
  Measurable.of_eval fun t => (R.info_measurable (hf t)).prodMk (R.day_law z t).measurable

theorem record_adapted {f : z.Ω × (ℕ → R.Vec) → ℕ → B}
    (hf : ∀ t, Measurable[R.info z t] (fun ω => f ω t)) (t : ℕ) :
    Measurable[R.info z t] (fun ω => R.seen t (fun j => (f ω j,ω.2 j))) := by
  refine Measurable.prodMk ?_ (hf t)
  refine @Measurable.of_eval _ _ _ (R.info z t) _ _ fun j => ?_
  exact ((hf j).mono (R.info_mono z j.isLt.le) le_rfl).prodMk (R.demand_adapted z j.isLt)

theorem adapted_fresh {f : z.Ω × (ℕ → R.Vec) → ℕ → B}
    (hf : ∀ t, Measurable[R.info z t] (fun ω => f ω t)) :
    R.Fresh ((R.experiment z).map fun ω t => (f ω t,ω.2 t)) := by
  have hm := R.record_map hf
  refine ⟨inferInstance, fun t => ?_⟩
  rw [Measure.map_map ((R.measurable_seen t).prodMk (by fun_prop)) hm,
    Measure.map_map (R.measurable_seen t) hm]
  exact (R.adapted_future (R.record_adapted hf t)).map_eq

variable {L : ℕ+}

theorem transformed_adapted (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) (t : ℕ) :
    Measurable[R.info z t] (fun ω => R.transformed h ξ π ω t) :=
  ((R.cont_project h).measurable.comp (R.run_adapted ξ π t).fst).prodMk
    ((R.cont_encode h).measurable.comp (R.run_adapted ξ π t))

@[fun_prop] theorem measurable_transformed (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) (t : ℕ) :
    Measurable (fun ω => R.transformed h ξ π ω t) :=
  R.info_measurable (R.transformed_adapted h ξ π t)

theorem transformed_fresh (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) :
    R.Fresh (R.transformedLaw h ξ π) :=
  R.adapted_fresh (f := R.transformed h ξ π) (R.transformed_adapted h ξ π)

theorem induced_fresh (s : R.State L) (π : R.Plan L z) : R.Fresh (R.induced s π) :=
  R.adapted_fresh (f := R.path s π) (R.path_adapted s π)

theorem record_fresh (ξ : R.Stock L) (π : R.Policy L z) : R.Fresh (R.record ξ π) :=
  R.adapted_fresh (f := R.run ξ π) (R.run_adapted ξ π)

theorem information_proof : R.informationGoal :=
  fun _ z π ξ => ⟨inferInstance, ⟨R.information z,fun _ => rfl⟩,fun t =>
    ⟨R.run_adapted ξ π t, (R.prior_future z t).map_eq⟩,R.record_fresh ξ π⟩

end OWMR.Retail
