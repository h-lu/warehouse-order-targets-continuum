module

public import Solution.StreamRuns

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s x y : R.State L} {D : ℕ → R.Vec}

namespace Control

def jointWalk (C : R.Control L) (x y : R.State L) (D : ℕ → R.Vec) : R.Joint L :=
  fun t => (((C.trajectory x D t).1,(C.trajectory y D t).1),D t)

end Control

namespace Ready
variable (H : R.Ready h C)
include H

theorem walk_meas (s : R.State L) (t : ℕ) :
    Measurable (fun D => C.walk s D t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact R.cont_nextState.measurable.comp
      ((ih.prodMk (H.prep.selector.1.comp ih)).prodMk (measurable_pi_apply t))

theorem pair_meas (s : R.State L) (t : ℕ) :
    Measurable (fun D => (C.trajectory s D t).1) :=
  (H.walk_meas s t).prodMk (H.prep.selector.1.comp (H.walk_meas s t))

theorem joint_meas (x y : R.State L) : Measurable (C.jointWalk x y) :=
  Measurable.of_eval fun t => ((H.pair_meas x t).prodMk (H.pair_meas y t)).prodMk
    (measurable_pi_apply t)

theorem walk_run (hs : s ∈ C.bandSet) : R.RunLaw R.stream (C.trajectory s) := by
  refine R.stream_run (H.pair_meas s) (fun t D E he => ?_) (fun _ _ => rfl) ?_
  · simp only [Control.trajectory,C.walk_agree he (rfl : s = s)]
  filter_upwards [R.stream_ae] with D hd
  exact ⟨fun t => (H.walk_in hs hd t).1.1,fun t => H.prep.feasible (H.walk_in hs hd t).1.1,
    fun _ => rfl⟩

theorem joint_coupled (hx : x ∈ C.bandSet) (hy : y ∈ C.bandSet) :
    R.Coupled (R.stream.map (C.jointWalk x y)) := by
  refine ⟨R.stream_fresh
    (f := fun D t => ((C.trajectory x D t).1,(C.trajectory y D t).1))
    (fun t => (H.pair_meas x t).prodMk (H.pair_meas y t)) (fun t D E he => ?_),?_⟩
  · simp only [Control.trajectory,C.walk_agree he (rfl : x = x),C.walk_agree he (rfl : y = y)]
  rw [Measure.map_map R.measurable_one (H.joint_meas x y),
    Measure.map_map R.measurable_two (H.joint_meas x y)]
  exact ⟨(H.walk_run hx).lawful,(H.walk_run hy).lawful⟩

theorem joint_band (hx : x ∈ C.bandSet) (hy : y ∈ C.bandSet) :
    R.Reference C (R.stream.map (C.jointWalk x y)) ∧
      ∀ᵐ u ∂R.stream.map (C.jointWalk x y), ∀ t,
        (u t).1.2.1 ∈ C.bandSet ∧ (u t).1.2.2 = C.f (u t).1.2.1 := by
  have hm := H.prep.bandCompact.isClosed.measurableSet
  have he := H.prep.selector.1
  constructor
  · refine ae_all_iff.mpr fun t => (ae_map_iff (H.joint_meas x y).aemeasurable
      ((hm.preimage (measurable_pi_apply t).fst.fst.fst).inter
        (measurableSet_eq_fun (measurable_pi_apply t).fst.fst.snd
          (he.comp (measurable_pi_apply t).fst.fst.fst)))).mpr ?_
    exact R.stream_ae.mono fun _ hd => ⟨H.walk_in hx hd _,rfl⟩
  · refine ae_all_iff.mpr fun t => (ae_map_iff (H.joint_meas x y).aemeasurable
      ((hm.preimage (measurable_pi_apply t).fst.snd.fst).inter
        (measurableSet_eq_fun (measurable_pi_apply t).fst.snd.snd
          (he.comp (measurable_pi_apply t).fst.snd.fst)))).mpr ?_
    exact R.stream_ae.mono fun _ hd => ⟨H.walk_in hy hd _,rfl⟩

end Ready
end OWMR.Retail
