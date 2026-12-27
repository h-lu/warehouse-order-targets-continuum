module

public import Solution.LipMaps

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

theorem lip_signals : HasLip (fun x : R.Pair L => R.signals x) := by
  have I := HasLip.ident (R.Pair L)
  refine ((I.fst.snd.eval _).sub I.snd.snd).prod (HasLip.pi fun j => ?_)
  cases j using Fin.cases with
  | zero => exact (HasLip.sum _ I.snd.fst.eval).sub (I.fst.snd.eval _)
  | succ i =>
    simp only [R.out_succ]
    exact (I.fst.fst.eval i).sub (I.snd.fst.eval i)

theorem lip_trim : HasLip (fun x : R.Out × ℝ => R.trimFlows x.1 x.2) := by
  have I := HasLip.ident (R.Out × ℝ)
  have T := HasLip.sum Finset.univ I.fst.eval
  unfold trimFlows
  refine (I.fst.sub (HasLip.pi fun j => ?_)).add (HasLip.pi fun j => ?_)
  · exact (I.fst.eval j).min (((T.sub I.snd).sub (HasLip.sum (Finset.Iio j) I.fst.eval)).max
      (HasLip.const 0))
  · cases j using Fin.cases with
    | zero => exact (I.snd.sub T).max (HasLip.const 0)
    | succ i => simp only [R.pack_succ]; exact HasLip.const _

theorem lip_repair : HasLip (fun x : R.State L × (ℝ × R.Out) => R.repair x.1 x.2) := by
  have I := HasLip.ident (R.State L × (ℝ × R.Out))
  have hp : HasLip (fun x : R.State L × (ℝ × R.Out) => R.onHand x.1) :=
    (HasLip.sum _ I.fst.fst.eval).sub (I.fst.snd.eval _)
  have ht := R.lip_trim.comp ((HasLip.pi fun j => (I.snd.snd.eval j).max (HasLip.const 0)).prod hp)
  simp only [repair_formula]
  exact (I.fst.fst.sub (HasLip.pi fun i => ht.eval i.succ)).prod
    ((I.fst.snd.eval _).sub (I.snd.fst.max (HasLip.const 0)))

theorem lip_Gi (i : Fin R.n) : HasLip (R.Gi i) := by
  refine ⟨‖R.H i‖₊ + ‖R.P i‖₊,lipschitzWith_of_nnNorm_deriv_le (R.diff_Gi i) fun x => ?_⟩
  change ‖deriv (R.Gi i) x‖ ≤ ‖R.H i‖ + ‖R.P i‖
  simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [R.min_slope i x,le_abs_self (R.P i),abs_nonneg (R.H i)],
    by linarith [R.max_slope i x,le_abs_self (R.H i),abs_nonneg (R.P i)]⟩

theorem cost_out (h : ℝ) (x : R.Pair L) :
    R.cost h x.1 x.2 = (∑ i, R.Gi i (R.u i h - x.2.1 i)) + h * R.out x 0 :=
  R.allocation_identity _ _ _

theorem lip_charge (h : ℝ) : HasLip (fun x : R.Pair L => R.cost h x.1 x.2) := by
  have I := HasLip.ident (R.Pair L)
  simp only [cost_out]
  exact (HasLip.sum _ fun i => (R.lip_Gi i).comp
    ((HasLip.const _).sub (I.snd.fst.eval i))).add (((R.lip_signals (L := L)).snd.eval 0).mul h)

@[fun_prop] theorem cont_proposed (l : ℝ) :
    Continuous (fun x : R.Pair L × R.Pair L => R.proposed l x.1 x.2) := by
  have hq : Continuous (R.quantity (L := L)) := R.lip_signals.cont.fst
  unfold proposed
  fun_prop

@[fun_prop] theorem cont_repair :
    Continuous (fun x : R.State L × (ℝ × R.Out) => R.repair x.1 x.2) := R.lip_repair.cont

end OWMR.Retail
