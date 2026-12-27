module

public import Solution.Future

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory

variable (R : Retail) {z : Seed} {t : ℕ}

theorem seed_adapted (z : Seed) (t : ℕ) :
    Measurable[R.info z t] (fun ω : z.Ω × (ℕ → R.Vec) => ω.1) :=
  (R.prior_adapted z t).fst

theorem demand_adapted (z : Seed) {k : ℕ} (hk : k < t) :
    Measurable[R.info z t] (fun ω : z.Ω × (ℕ → R.Vec) => ω.2 k) :=
  (measurable_pi_apply (⟨k,hk⟩ : Fin t)).comp (R.prior_adapted z t).snd

theorem info_measurable {Y : Type} [MeasurableSpace Y] {f : z.Ω × (ℕ → R.Vec) → Y}
    (hf : Measurable[R.info z t] f) : Measurable f :=
  hf.mono (R.info_le _ _) le_rfl

theorem adapted_future {Y : Type} [MeasurableSpace Y] {f : z.Ω × (ℕ → R.Vec) → Y}
    (hf : Measurable[R.info z t] f) :
    MeasurePreserving (fun ω => (f ω, R.future z t ω))
      (R.experiment z) (((R.experiment z).map f).prod R.stream) := by
  have hp := R.prior_law z t
  have hu := R.future_law z t
  have hi : IndepFun (R.prior z t) (R.future z t) (R.experiment z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hp.measurable.aemeasurable
      hu.measurable.aemeasurable).mpr (by rw [hp.map_eq, hu.map_eq]; exact (R.prior_future z t).map_eq)
  have hi' : IndepFun f (R.future z t) (R.experiment z) :=
    (IndepFun_iff _ _ _).mpr fun s u hs hu =>
      (IndepFun_iff _ _ _).mp hi s u (measurable_iff_comap_le.mp hf s hs) hu
  exact ⟨(R.info_measurable hf).prodMk hu.measurable, by
    rw [hi'.map_prod_eq_prod_map_map (R.info_measurable hf).aemeasurable
      hu.measurable.aemeasurable,hu.map_eq]⟩

theorem adapted_window {Y : Type} [MeasurableSpace Y] {f : z.Ω × (ℕ → R.Vec) → Y}
    (hf : Measurable[R.info z t] f) (m : ℕ) :
    MeasurePreserving (fun ω => (f ω,fun j : Fin m => ω.2 (t+j.val)))
      (R.experiment z) (((R.experiment z).map f).prod (R.words m)) :=
  ((MeasurePreserving.id _).prod
    (show MeasurePreserving (fun D : ℕ → R.Vec => fun j : Fin m => D j.val)
      R.stream (R.words m) from ⟨by fun_prop, R.stream_words Fin.val_injective⟩)).comp
        (R.adapted_future hf)

theorem adapted_day {Y : Type} [MeasurableSpace Y] {f : z.Ω × (ℕ → R.Vec) → Y}
    (hf : Measurable[R.info z t] f) :
    MeasurePreserving (fun ω => (f ω,ω.2 t))
      (R.experiment z) (((R.experiment z).map f).prod R.day) :=
  ((MeasurePreserving.id _).prod (R.stream_eval 0)).comp (R.adapted_future hf)

variable {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {step : S → A → R.Vec → S}

theorem adapted_history
    (hs : Measurable (fun v : (S × A) × R.Vec => step v.1.1 v.1.2 v.2))
    {s : z.Ω × (ℕ → R.Vec) → S} (h : Measurable[R.info z 0] s)
    (π : Rule z S A R.Vec) (t : ℕ) :
    Measurable[R.info z t] (fun ω => history step (s ω) π ω t) := by
  induction t with
  | zero => exact h.prodMk measurable_const
  | succ t ih =>
    have hm := ih.mono (R.info_mono z (Nat.le_succ t)) le_rfl
    have ha := (π.measurable t).comp ((R.seed_adapted z (t+1)).prodMk hm)
    have hd := R.demand_adapted z (Nat.lt_succ_self t)
    exact (hs.comp ((hm.fst.prodMk ha).prodMk hd)).prodMk
      (@measurable_snoc _ _ (R.info z (t+1)) _ _ _ _ hm.snd (hm.fst.prodMk (ha.prodMk hd)))

theorem adapted_play
    (hs : Measurable (fun v : (S × A) × R.Vec => step v.1.1 v.1.2 v.2))
    {s : z.Ω × (ℕ → R.Vec) → S} (h : Measurable[R.info z 0] s)
    (π : Rule z S A R.Vec) (t : ℕ) :
    Measurable[R.info z t] (fun ω => play step (s ω) π ω t) := by
  have hm := R.adapted_history hs h π t
  exact hm.fst.prodMk ((π.measurable t).comp ((R.seed_adapted z t).prodMk hm))

variable {L : ℕ+}

theorem run_adapted (ξ : R.Stock L) (π : R.Policy L z) (t : ℕ) :
    Measurable[R.info z t] (fun ω => R.run ξ π ω t) :=
  R.adapted_play (step := R.step) R.cont_step.measurable (s := fun _ => ξ)
    measurable_const π t

theorem path_adapted (s : R.State L) (π : R.Plan L z) (t : ℕ) :
    Measurable[R.info z t] (fun ω => R.path s π ω t) :=
  R.adapted_play (step := R.nextState) R.cont_nextState.measurable (s := fun _ => s)
    measurable_const π t

@[fun_prop] theorem measurable_run (ξ : R.Stock L) (π : R.Policy L z) (t : ℕ) :
    Measurable (fun ω => R.run ξ π ω t) := R.info_measurable (R.run_adapted ξ π t)

@[fun_prop] theorem measurable_path (s : R.State L) (π : R.Plan L z) (t : ℕ) :
    Measurable (fun ω => R.path s π ω t) := R.info_measurable (R.path_adapted s π t)

end OWMR.Retail
