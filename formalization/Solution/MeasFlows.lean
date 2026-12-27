module

public import Solution.Flows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {x y : R.Pair L}
  {u v : R.Out} {p e ρ : ℝ}

@[fun_prop] theorem cont_pack :
    Continuous (fun z : ℝ × R.Vec => R.pack z.1 z.2) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => exact continuous_fst
  | succ i => simp only [R.pack_succ]; fun_prop

@[fun_prop] theorem cont_out : Continuous (R.out (L := L)) :=
  R.cont_pack.comp ((show Continuous (fun x : R.Pair L => (∑ i, x.2.1 i) - R.front x.1)
    by fun_prop).prodMk (by fun_prop))

@[fun_prop] theorem cont_ships : Continuous R.ships :=
  continuous_pi fun i => continuous_apply i.succ

@[fun_prop] theorem cont_onHand : Continuous (R.onHand (L := L)) := by unfold onHand; fun_prop

@[fun_prop] theorem cont_fill :
    Continuous (fun z : R.Out × ℝ => R.fill z.1 z.2) := cont_takeUp

@[fun_prop] theorem cont_largeFlows :
    Continuous (fun z : R.Out × ℝ => R.largeFlows z.1 z.2) := by
  unfold largeFlows fill
  fun_prop

theorem smallFlows_meas :
    Measurable (fun z : R.Out × ℝ => R.smallFlows z.1 z.2) := by
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd)
    (measurable_fst.sub R.cont_fill.measurable) (Measurable.of_eval fun j => ?_)
  refine ((measurable_pi_apply j).comp measurable_fst).sub
    (Measurable.ite ?_ measurable_snd measurable_const)
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt measurable_const (by fun_prop)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (f := fun z : R.Out × ℝ => z.1 i) (by fun_prop) measurable_const

namespace Ready
variable {R} {h : ℝ} {C : R.Control L} {J : ℕ} (H : R.Ready h C)
include H

theorem round_meas (hj : 2 ≤ J) :
    Measurable (fun z : R.State L × R.State L => C.roundP J z.1 z.2) := by
  have hm : Measurable (fun z : R.State L × R.State L => C.f z.1) :=
    H.prep.selector.1.comp measurable_fst
  refine Measurable.ite (measurableSet_lt measurable_const
    (R.cont_order.measurable.comp (measurable_fst.prodMk hm)))
    ((R.cont_back.measurable.comp measurable_snd).min ?_) (R.cont_back.measurable.comp measurable_snd)
  exact (C.meas_ceiling hj (H.spacing_pos hj).le).comp hm.snd

theorem gridAction_meas (hj : 2 ≤ J) :
    Measurable (fun z : R.State L × R.State L => C.gridAction J z.1 z.2) := by
  let f := fun z : R.State L × R.State L => R.out (z.1,C.f z.1)
  have hf : Measurable f :=
    R.cont_out.measurable.comp (measurable_fst.prodMk (H.prep.selector.1.comp measurable_fst))
  refine Measurable.prodMk (measurable_snd.fst.sub (R.cont_ships.measurable.comp ?_)) (H.round_meas hj)
  have hc : MeasurableSet {z | ∃ i, R.ships (f z) i < C.ρ} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt ((measurable_pi_apply i).comp (R.cont_ships.measurable.comp hf)) measurable_const
  refine Measurable.ite hc (R.smallFlows_meas.comp (hf.prodMk (by fun_prop))) ?_
  exact R.cont_largeFlows.measurable.comp
    ((hf.add (R.cont_pack.measurable.comp (measurable_const.prodMk
      (measurable_snd.fst.sub measurable_fst.fst)))).prodMk (by fun_prop))

end Ready
end OWMR.Retail
