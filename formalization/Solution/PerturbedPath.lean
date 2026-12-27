module

public import Solution.LipRepair

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {F G : R.State L → (ℕ → R.Vec) → R.Process L}

namespace AdaptedPath
variable (A : R.AdaptedPath F) (B : R.AdaptedPath G)
include A B

theorem perturb (l : ℝ) :
    R.AdaptedPath (fun s D => R.perturbed l (F s D) (G s D)) := by
  let T := fun t (z : R.State L × (ℕ → R.Vec)) => R.perturbedState l (F z.1 z.2) (G z.1 z.2) t
  have hm (t : ℕ) : Measurable (T t) := by
    induction t with
    | zero => exact (A.meas 0).fst
    | succ t ih =>
      have hp := (R.cont_proposed l).measurable.comp ((A.meas t).prodMk (B.meas t))
      simp only [T,perturbedState,A.1]
      exact R.cont_nextState.measurable.comp
        ((ih.prodMk (R.cont_repair.measurable.comp (ih.prodMk hp))).prodMk
          ((measurable_pi_apply t).comp measurable_snd))
  refine adaptedPath_of A.1 (fun t => (hm t).prodMk (R.cont_repair.measurable.comp ((hm t).prodMk
    ((R.cont_proposed l).measurable.comp ((A.meas t).prodMk (B.meas t)))))) ?_
  intro t s D E he
  have hv : R.perturbedState l (F s D) (G s D) t = R.perturbedState l (F s E) (G s E) t := by
    induction t with
    | zero => simp only [perturbedState,A.agree 0 s D E he]
    | succ t ih =>
      have ha : ∀ j < t, D j = E j := fun j hj => he _ (by omega)
      simp only [perturbedState,A.1,ih ha,he t (by omega),A.agree _ s D E ha,B.agree _ s D E ha]
  simp only [perturbed,hv,A.agree _ s D E he,B.agree _ s D E he]

omit B in
theorem positive :
    R.AdaptedPath (fun s D => R.positivePart (F s D)) := by
  have hc (t : ℕ) : Measurable (fun z : R.State L × (ℕ → R.Vec) =>
      ((fun i => max ((F z.1 z.2 t).1.2.1 i) 0),(F z.1 z.2 t).1.2.2)) := by
    have ha := A.meas t
    fun_prop
  have hm (t : ℕ) : Measurable (fun z : R.State L × (ℕ → R.Vec) => R.clippedState (F z.1 z.2) t) := by
    induction t with
    | zero => exact (A.meas 0).fst
    | succ t ih =>
      simp only [clippedState,A.1]
      exact R.cont_nextState.measurable.comp
        ((ih.prodMk (hc t)).prodMk ((measurable_pi_apply t).comp measurable_snd))
  refine adaptedPath_of A.1 (fun t => (hm t).prodMk (hc t)) ?_
  intro t s D E he
  have hv : R.clippedState (F s D) t = R.clippedState (F s E) t := by
    induction t with
    | zero => simp only [clippedState,A.agree 0 s D E he]
    | succ t ih =>
      have ha : ∀ j < t, D j = E j := fun j hj => he _ (by omega)
      simp only [clippedState,A.1,ih ha,he t (by omega),A.agree _ s D E ha]
  simp only [positivePart,hv,A.agree _ s D E he]

end AdaptedPath
end OWMR.Retail
