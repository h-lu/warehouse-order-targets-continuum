module

public import Solution.FixedWalk

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a c : ℝ} {V : R.State L → ℝ}
  {f : R.State L → R.Vec} {s : R.State L} {D : ℕ → R.Vec}

namespace FixedSelector
variable (F : R.FixedSelector h a c V f)
include F

theorem walk_mem (ha : a ≤ 0) (hs : s ∈ R.fixedSet L a) (hd : ∀ t, D t ∈ R.box) (j : ℕ) :
    R.fixedWalk a f s D j ∈ R.fixedSet L a := by
  induction j with
  | zero => exact hs
  | succ j ih => exact R.fixed_next ha ih (F.2 _ ih).1 (hd _)

theorem before_mem (ha : a ≤ 0) (hs : s ∈ R.fixedSet L a) {u : R.Vec} (hu : u ∈ R.box) :
    R.beforeOrder a f s u ∈ R.fixedSet L a := by
  have hx := F.walk_mem ha hs (D := fun _ => R.A) (fun _ => ⟨R.A_nonneg,le_rfl⟩) L
  exact R.fixed_next ha hx (F.2 _ hx).1 hu

theorem walk_meas (s : R.State L) (j : ℕ) :
    Measurable (fun D => R.fixedWalk a f s D j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact R.cont_nextState.measurable.comp
      ((ih.prodMk ((F.1.comp ih).prodMk measurable_const)).prodMk (measurable_pi_apply j))

theorem receipt_meas (s : R.State L) (u : R.Vec) :
    Measurable (R.atReceipt a f s u) := F.walk_meas _ _

theorem walk_law (ha : a ≤ 0) (hs : s ∈ R.fixedSet L a) :
    ∃ Q, R.FixedProcess h a c V s Q ∧
      ∀ j, (R.marginal Q j).fst = R.stream.map (fun D => R.fixedWalk a f s D j) := by
  obtain ⟨π,hu⟩ := R.uses_exists (F.1.prodMk (measurable_const (a := a))) s trivialSeed
  have hπ := R.follows_fixed ha hs (f := f) (fun _ hx => (F.2 _ hx).1) hu
  have hm := R.record_map (f := R.path s π) (R.path_adapted s π)
  have h₀ : ∀ᵐ u ∂R.induced s π, (u 0).1.1 = s :=
    (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0).fst.fst
      measurable_const)).mpr (Eventually.of_forall fun _ => rfl)
  have h₁ : ∀ᵐ u ∂R.induced s π, ∀ t, (u t).1.1 ∈ R.fixedSet L a ∧
      (u t).1.2 = (f (u t).1.1,a) := by
    refine ae_all_iff.mpr fun t => (ae_map_iff hm.aemeasurable
      (((R.fixed_closed L a).measurableSet.preimage (measurable_pi_apply t).fst.fst).inter
        (measurableSet_eq_fun (measurable_pi_apply t).fst.snd
          ((F.1.comp (measurable_pi_apply t).fst.fst).prodMk measurable_const)))).mpr ?_
    filter_upwards [hπ,hu] with ω hω he'
    exact ⟨(hω t).1,he' t⟩
  refine ⟨_,⟨R.induced_lawful (R.fixed_follows hπ),?_⟩,fun j => ?_⟩
  · filter_upwards [h₀,h₁] with u hx hy
    refine ⟨hx,fun t => ⟨(hy t).1,congrArg Prod.snd (hy t).2,?_⟩⟩
    rw [(hy t).2]
    exact F.2 _ (hy t).1
  · have he : (R.experiment trivialSeed).map Prod.snd = R.stream :=
      measurePreserving_snd.map_eq
    rw [Measure.fst,marginal,induced,Measure.map_map measurable_fst (measurable_pi_apply j).fst,
      Measure.map_map (measurable_fst.comp (measurable_pi_apply j).fst) hm,← he,Measure.map_map (F.walk_meas _ j)
        measurable_snd]
    apply Measure.map_congr
    filter_upwards [hu] with ω hω
    change (R.path s π ω j).1 = R.fixedWalk a f s ω.2 j
    induction j with
    | zero => rfl
    | succ j ih => rw [R.path_step,hω,ih]; rfl

end FixedSelector
end OWMR.Retail
