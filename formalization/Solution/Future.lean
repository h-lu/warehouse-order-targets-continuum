module

public import Solution.Coordinates
public import Solution.Laplace

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory


theorem split_iid {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (t : ℕ) :
    MeasurePreserving (fun D : ℕ → X => ((fun i : Fin t => D i.val), fun j => D (t+j)))
      (Measure.infinitePi fun _ => μ)
      ((Measure.pi fun _ : Fin t => μ).prod (Measure.infinitePi fun _ : ℕ => μ)) := by
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let f := fun D : ℕ → X => fun i : Fin t => D i.val
  let g := fun D : ℕ → X => fun j => D (t+j)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hi : iIndepFun (fun i : ℕ => fun D : ℕ → X => D i) ν :=
    iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ x => x) (fun _ => measurable_id)
  have h := hi.indepFun_set (Iio t) (Ici t)
    (disjoint_left.mpr fun i ha hb => (show i < t from ha).not_ge hb) (fun _ => measurable_pi_apply _)
  have hfg : IndepFun f g ν := h.comp
    (φ := fun y : Iio t → X => fun i : Fin t => y ⟨i.val, i.isLt⟩)
    (ψ := fun y : Ici t → X => fun j : ℕ => y ⟨t+j, Nat.le_add_right _ _⟩) (by fun_prop) (by fun_prop)
  have hl : ν.map f = Measure.pi fun _ => μ :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => μ) Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  have hr : ν.map g = ν :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => μ)
      (f := fun j => t+j) (fun _ _ h => Nat.add_left_cancel h)
  refine ⟨hf.prodMk hg, (hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).trans ?_⟩
  rw [hl,hr]

variable (R : Retail) {z : Seed}

theorem prior_future (z : Seed) (t : ℕ) :
    MeasurePreserving (fun ω => (R.prior z t ω,R.future z t ω))
      (R.experiment z) ((z.law.prod (R.words t)).prod R.stream) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp
    ((MeasurePreserving.id z.law).prod (split_iid R.day t))

@[fun_prop] theorem measurable_prior (z : Seed) (t : ℕ) : Measurable (R.prior z t) :=
  (R.prior_future z t).measurable.fst

@[fun_prop] theorem measurable_future (z : Seed) (t : ℕ) : Measurable (R.future z t) :=
  (R.prior_future z t).measurable.snd

theorem prior_law (z : Seed) (t : ℕ) :
    MeasurePreserving (R.prior z t) (R.experiment z) (z.law.prod (R.words t)) :=
  measurePreserving_fst.comp (R.prior_future z t)

theorem future_law (z : Seed) (t : ℕ) :
    MeasurePreserving (R.future z t) (R.experiment z) R.stream :=
  measurePreserving_snd.comp (R.prior_future z t)

theorem stream_eval (t : ℕ) :
    MeasurePreserving (fun D : ℕ → R.Vec => D t) R.stream R.day :=
  measurePreserving_eval_infinitePi _ _

theorem day_law (z : Seed) (t : ℕ) :
    MeasurePreserving (fun ω : z.Ω × (ℕ → R.Vec) => ω.2 t) (R.experiment z) R.day :=
  (R.stream_eval t).comp measurePreserving_snd

theorem stream_ae : ∀ᵐ D ∂R.stream, ∀ t, D t ∈ R.box :=
  ae_all_iff.mpr fun t => (R.stream_eval t).quasiMeasurePreserving.ae R.day_ae

theorem experiment_ae (z : Seed) : ∀ᵐ ω ∂R.experiment z, ∀ t, ω.2 t ∈ R.box :=
  ae_all_iff.mpr fun t => (R.day_law z t).quasiMeasurePreserving.ae R.day_ae

theorem prior_adapted (z : Seed) (t : ℕ) : Measurable[R.info z t] (R.prior z t) :=
  measurable_iff_comap_le.mpr le_rfl

theorem info_le (z : Seed) (t : ℕ) : R.info z t ≤ (inferInstance :
    MeasurableSpace (z.Ω × (ℕ → R.Vec))) :=
  measurable_iff_comap_le.mp (R.measurable_prior z t)

theorem info_mono (z : Seed) : Monotone (R.info z) := by
  intro t s h
  apply measurable_iff_comap_le.mp
  exact (show Measurable (fun u : z.Ω × (Fin s → R.Vec) =>
      (u.1, fun j : Fin t => u.2 (Fin.castLE h j))) by fun_prop).comp
    (R.prior_adapted z s)

def information (z : Seed) :
    Filtration ℕ (inferInstance : MeasurableSpace (z.Ω × (ℕ → R.Vec))) :=
  ⟨R.info z, R.info_mono z, R.info_le z⟩

end OWMR.Retail
