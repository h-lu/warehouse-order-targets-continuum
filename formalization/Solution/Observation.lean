module

public import Solution.Graph

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory
open scoped unitInterval

theorem tape_ext {Y : Type} [MeasurableSpace Y] {μ ν : Measure (ℕ → Y)} [IsFiniteMeasure μ]
    (h : ∀ t : ℕ, μ.map (fun u => fun j : Fin t => u j.val) =
      ν.map (fun u => fun j : Fin t => u j.val)) : μ = ν := by
  let P := fun J : Finset ℕ => μ.map (J.restrict (π := fun _ => Y))
  refine IsProjectiveLimit.unique (P := P) (fun _ => rfl) ?_
  intro J
  let m := J.sup id + 1
  let k : J → Fin m := fun j => ⟨j.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) j.property)⟩
  let g := fun y : Fin m → Y => fun j : J => y (k j)
  have hg : Measurable g := by unfold g; fun_prop
  have hu := congrArg (Measure.map g) (h m)
  rw [Measure.map_map hg (by fun_prop),Measure.map_map hg (by fun_prop)] at hu
  exact hu.symm

variable (R : Retail) {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
  {z : Seed} {step : S → A → R.Vec → S}

abbrev Obs (S A : Type) (t : ℕ) := (Fin t → (S × A) × R.Vec) × S

def obs (t : ℕ) (u : R.Tape (S × A)) : R.Obs S A t :=
  (fun j => u j.val,(u t).1.1)

def chosen (t : ℕ) (u : R.Tape (S × A)) := (R.obs t u,(u t).1.2)

def toObs {t : ℕ} (H : History S A R.Vec t) : R.Obs S A t :=
  (fun j => (((H.2 j).1,(H.2 j).2.1),(H.2 j).2.2), H.1)

def addObs (step : S → A → R.Vec → S) (t : ℕ)
    (q : (R.Obs S A t × A) × R.Vec) : R.Obs S A (t+1) :=
  (Fin.snoc (α := fun _ => (S × A) × R.Vec) q.1.1.1 ((q.1.1.2,q.1.2),q.2),
    step q.1.1.2 q.1.2 q.2)

@[fun_prop] theorem measurable_obs (t : ℕ) :
    Measurable (R.obs (S := S) (A := A) t) := by unfold obs; fun_prop

@[fun_prop] theorem measurable_chosen (t : ℕ) :
    Measurable (R.chosen (S := S) (A := A) t) := by unfold chosen; fun_prop

@[fun_prop] theorem measurable_toObs (t : ℕ) :
    Measurable (R.toObs (S := S) (A := A) (t := t)) := by unfold toObs; fun_prop

theorem measurable_addObs
    (hs : Measurable (fun q : (S × A) × R.Vec => step q.1.1 q.1.2 q.2)) (t : ℕ) :
    Measurable (R.addObs step t) :=
  (measurable_snoc measurable_fst.fst.fst
    ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd)).prodMk
    (hs.comp ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd))

omit [MeasurableSpace S] [MeasurableSpace A] in
theorem obs_step {u : R.Tape (S × A)} (t : ℕ)
    (ht : (u (t+1)).1.1 = step (u t).1.1 (u t).1.2 (u t).2) :
    R.obs (t+1) u = R.addObs step t (R.chosen t u,(u t).2) := by
  refine Prod.ext (funext fun i => ?_) ht
  induction i using Fin.lastCases with
  | last => simp only [obs,addObs,Fin.snoc_last]; rfl
  | cast j => simp only [obs,addObs,Fin.snoc_castSucc]; rfl

def evolves (step : S → A → R.Vec → S) (Q : Measure (R.Tape (S × A))) : Prop :=
  ∀ᵐ u ∂Q, ∀ t, (u (t+1)).1.1 = step (u t).1.1 (u t).1.2 (u t).2

def Samples (Q : Measure (R.Tape (S × A))) (K : ∀ t, Kernel (R.Obs S A t) A) : Prop :=
  ∀ t, Q.map (R.chosen t) = (Q.map (R.obs t)).compProd (K t)

def initialLaw (Q : Measure (R.Tape (S × A))) : Measure S := Q.map fun u => (u 0).1.1

theorem obs_start (Q : Measure (R.Tape (S × A))) :
    Q.map (R.obs 0) = (R.initialLaw Q).map (fun s => (Fin.elim0,s)) := by
  rw [initialLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (fun f => Q.map f) (funext fun u => Prod.ext (funext fun j => Fin.elim0 j) rfl)

theorem obs_ext {Q Q' : Measure (R.Tape (S × A))} [IsFiniteMeasure Q]
    (he : ∀ t, Q.map (R.obs t) = Q'.map (R.obs t)) : Q = Q' := by
  refine tape_ext fun t => ?_
  have h := congrArg (Measure.map Prod.fst) (he t)
  rw [Measure.map_map measurable_fst (R.measurable_obs t),
    Measure.map_map measurable_fst (R.measurable_obs t)] at h
  exact h

end OWMR.Retail
