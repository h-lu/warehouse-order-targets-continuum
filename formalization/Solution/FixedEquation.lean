module

public import Solution.FixedLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {h a c : ℝ} {V : R.State L → ℝ}
  {β : ℕ → ℝ}

theorem dp_one (R : Retail) (h : ℝ) (V : R.State L → ℝ) (s : R.State L) (b : R.Action) :
    R.dp h 1 V s b = R.objective h V s b := by simp [dp,objective]

namespace FlatLimit
variable (H : R.FlatLimit h a c V β)
include H

theorem bound : ∃ K : ℝ, 0 ≤ K ∧ R.UniformBound a K V := by
  obtain ⟨K,hK,hk⟩ := R.fixed_uniform L
  have Hk n := hk _ _ _ (H.params n)
  refine ⟨K,hK,fun s hs => ⟨isClosed_Icc.mem_of_tendsto (H.uniform.point hs)
    (Eventually.of_forall fun n => (Hk n s hs).1),fun t ht => ?_⟩⟩
  exact le_of_tendsto ((H.uniform.point hs).sub (H.uniform.point ht)).abs
    (Eventually.of_forall fun n => (Hk n s hs).2 t ht)

theorem cont : ContinuousOn V (R.fixedSet L a) := by
  obtain ⟨K,hK,hk⟩ := H.bound
  apply LipschitzOnWith.continuousOn (K := ⟨K,hK⟩)
  exact lipschitzOnWith_iff_norm_sub_le.mpr fun s hs t ht => by
    rw [Real.norm_eq_abs]; exact (hk s hs).2 t ht

theorem convex : ConvexOn ℝ (R.fixedSet L a) V :=
  H.uniform.convex (fun n =>
    (H.params n).convex.sub (concaveOn_const _ (H.params n).convex.1))

theorem trim (hs : s ∈ R.fixedSet L a) (ht : t ∈ R.fixedSet L a) (he : t.2 = s.2)
    (hr : ∀ i, min (s.1 i) (R.LA L) ≤ t.1 i) : V t ≤ V s :=
  le_of_tendsto_of_tendsto (H.uniform.point ht) (H.uniform.point hs)
    (Eventually.of_forall fun n => sub_le_sub ((H.params n).trim hs ht he hr) le_rfl)

theorem short (hs : s ∈ R.fixedSet L a) : V (R.shortState s) = V s :=
  tendsto_nhds_unique_of_eventuallyEq (H.uniform.point (R.short_fixed hs)) (H.uniform.point hs)
    (Eventually.of_forall fun n => congrArg (· - _) ((H.params n).short hs))

theorem lhs (hs : s ∈ R.fixedSet L a) :
    Tendsto (fun n => R.fixedPV h a (β n) s - β n * R.fixedInf L h a (β n))
      atTop (𝓝 (c + V s)) := by
  refine (H.gain.add (H.uniform.point hs)).congr' (Eventually.of_forall fun n => ?_)
  simp only [centered]; ring

theorem rhs {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (hs : s ∈ R.fixedSet L a)
    {x : ℕ → R.Vec} {w : R.Vec} (hw : R.Allowed s (w,a)) (hx : ∀ n, R.Allowed s (x n,a))
    (hl : Tendsto x atTop (𝓝 w)) :
    Tendsto (fun n => R.dp h (β (j n)) (R.fixedPV h a (β (j n))) s (x n,a) -
      β (j n)*R.fixedInf L h a (β (j n))) atTop (𝓝 (R.dp h 1 V s (w,a))) := by
  rw [dp_one]
  have ha := (H.params 0).coord.2.le
  refine (R.dp_avg_limit h (R.fixed_closed _ _) (H.uniform.seq hj)
    (fun n => (H.params (j n)).cont.sub continuousOn_const) H.cont (H.limit.comp hj)
    (x := fun n => (s,x n,a)) (q := (s,w,a)) (fun _ => R.fixed_next ha hs hw)
    (fun n _ => R.fixed_next ha hs (hx n))
    (tendsto_const_nhds.prodMk_nhds (hl.prodMk_nhds tendsto_const_nhds))).congr'
    (Eventually.of_forall fun n => ?_)
  exact R.shift_dp _ _ _ (R.fixed_integrable ha (H.params (j n)).cont hs (hx n))

theorem stage : R.FStep h a 1 (fun s => c+V s) V := by
  refine ⟨H.cont,fun s hs v hv => le_of_tendsto_of_tendsto (H.lhs hs)
    (H.rhs (j := id) tendsto_id hs hv (x := fun _ => v) (fun _ => hv) tendsto_const_nhds)
    (Eventually.of_forall fun n => sub_le_sub ((H.params n).stage.le s hs v hv) le_rfl),?_⟩
  intro s hs
  choose v hv he using fun n => (H.params n).stage.eq s hs
  obtain ⟨⟨w,p⟩,j,hj,ht⟩ := R.choice_subseq (x := fun _ => s) (b := fun n => (v n,a))
    tendsto_const_nhds (fun n => R.fixed_choice (H.params n).coord.1 (hv n))
  change Tendsto (fun n => (v (j n),a)) atTop (𝓝 (w,p)) at ht
  have hp : p = a := tendsto_nhds_unique (f := fun _ : ℕ => a) ((continuous_snd.tendsto (w,p)).comp ht) tendsto_const_nhds
  subst p
  have hw : R.Allowed s (w,a) := (R.closed_allowed L).mem_of_tendsto
    (tendsto_const_nhds.prodMk_nhds ht) (Eventually.of_forall fun n => hv (j n))
  exact ⟨w,hw,tendsto_nhds_unique_of_eventuallyEq ((H.lhs hs).comp hj.tendsto_atTop)
    (H.rhs hj.tendsto_atTop hs hw (x := v ∘ j) (fun n => hv (j n)) ((continuous_fst.tendsto (w,a)).comp ht))
    (Eventually.of_forall fun n => congrArg (· - _) (he (j n)))⟩

end FlatLimit

end OWMR.Retail
