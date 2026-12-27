module

public import Solution.MeasFlows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {F : R.State L → (ℕ → R.Vec) → R.Process L}

theorem adaptedPath_of (hd : ∀ s D t, (F s D t).2 = D t)
    (hm : ∀ t, Measurable (fun z : R.State L × (ℕ → R.Vec) => (F z.1 z.2 t).1))
    (ha : ∀ t s D E, (∀ j < t, D j = E j) → (F s D t).1 = (F s E t).1) : R.AdaptedPath F := by
  refine ⟨hd,fun t => ?_⟩
  let g : (R.State L × (Fin t → R.Vec)) → ℕ → R.Vec :=
    fun v j => if hj : j < t then v.2 ⟨j,hj⟩ else 0
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro j
    unfold g
    split <;> fun_prop
  exact ⟨_,(hm t).comp (measurable_fst.prodMk hg),fun _ _ =>
    ha _ _ _ _ (fun j hj => by simp [g,hj])⟩

namespace AdaptedPath
variable (A : R.AdaptedPath F)
include A

theorem meas (t : ℕ) : Measurable (fun z : R.State L × (ℕ → R.Vec) => (F z.1 z.2 t).1) := by
  obtain ⟨f,hf,he⟩ := A.2 t
  simp_rw [he]
  exact hf.comp (by fun_prop)

theorem pair (s : R.State L) (t : ℕ) : Measurable (fun D => (F s D t).1) :=
  (A.meas t).comp (measurable_const.prodMk measurable_id)

theorem process (s : R.State L) : Measurable (F s) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.prod
  · exact A.pair _ _
  · simp only [A.1]; exact measurable_pi_apply _

theorem agree (t : ℕ) (s : R.State L) (D E : ℕ → R.Vec) (ha : ∀ j < t, D j = E j) :
    (F s D t).1 = (F s E t).1 := by
  obtain ⟨f,_,he⟩ := A.2 t
  rw [he,he,show (fun j : Fin t => D j.val) = (fun j => E j.val) from funext
    fun j => ha _ j.isLt]

theorem run {s : R.State L} (hp : ∀ D, R.InBox D → R.ReducedRun (fun j => (F s D j).1) D) :
    R.RunLaw R.stream (F s) :=
  R.stream_run (A.pair s) (fun t => A.agree t s) (A.1 s) (R.stream_ae.mono hp)

end AdaptedPath

namespace Ready
variable (H : R.Ready h C)
include H

theorem walk_joint_meas (t : ℕ) :
    Measurable (fun z : R.State L × (ℕ → R.Vec) => C.walk z.1 z.2 t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    exact R.cont_nextState.measurable.comp ((ih.prodMk (H.prep.selector.1.comp ih)).prodMk
      ((measurable_pi_apply t).comp measurable_snd))

theorem reference_adapted : R.AdaptedPath C.trajectory := by
  refine adaptedPath_of (fun _ _ _ => rfl) (fun t => (H.walk_joint_meas t).prodMk
    (H.prep.selector.1.comp (H.walk_joint_meas t))) (fun t s D E he => ?_)
  simp only [Control.trajectory,C.walk_agree he (rfl : s = s)]

theorem grid_meas (hj : 2 ≤ J) (t : ℕ) :
    Measurable (fun z : R.State L × (ℕ → R.Vec) => C.gridState J z.1 z.2 t) := by
  induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    exact R.cont_nextState.measurable.comp ((ih.prodMk ((H.gridAction_meas hj).comp
      ((H.walk_joint_meas t).prodMk ih))).prodMk ((measurable_pi_apply t).comp measurable_snd))

theorem grid_adapted (hj : 2 ≤ J) : R.AdaptedPath (C.rounded J) := by
  refine adaptedPath_of (fun _ _ _ => rfl)
    (fun t => (H.grid_meas hj t).prodMk ((H.gridAction_meas hj).comp
      ((H.walk_joint_meas t).prodMk (H.grid_meas hj t)))) (fun t s D E he => ?_)
  have hs : C.gridState J s D t = C.gridState J s E t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hh : ∀ j < t, D j = E j := fun j hj => he j (by omega)
      rw [Control.gridState,Control.gridState,he _ (by omega),ih hh,C.walk_agree hh (rfl : s = s)]
  simp only [Control.rounded,hs,C.walk_agree he (rfl : s = s)]

end Ready
end OWMR.Retail
