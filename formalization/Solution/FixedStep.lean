module

public import Solution.FixedDomain

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {v : R.Vec} {h a β : ℝ}
  {V U : R.State L → ℝ}

/-- A stage over the fixed-coordinate feasible set. -/
structure FStep (h a β : ℝ) (U V : R.State L → ℝ) : Prop where
  cont : ContinuousOn V (R.fixedSet L a)
  le : ∀ s ∈ R.fixedSet L a, ∀ v, R.Allowed s (v,a) → U s ≤ R.dp h β V s (v,a)
  eq : ∀ s ∈ R.fixedSet L a, ∃ v, R.Allowed s (v,a) ∧ U s = R.dp h β V s (v,a)

def fixedTest (a : ℝ) (V : R.State L → ℝ) : R.State L → ℝ := V ∘ R.retractPipe a

theorem cont_fixedTest (ha : a ≤ 0) (hv : ContinuousOn V (R.fixedSet L a)) :
    ContinuousOn (R.fixedTest a V) {s | R.Reduced s} :=
  hv.comp (R.cont_retract a).continuousOn (fun _ => R.retract_mem ha)

theorem fixedTest_eq (V : R.State L → ℝ) (hs : s ∈ R.fixedSet L a) :
    R.fixedTest a V s = V s := congrArg V (R.retract_eq hs)

theorem fixed_integrable (ha : a ≤ 0) (hv : ContinuousOn V (R.fixedSet L a))
    (hs : s ∈ R.fixedSet L a) (hu : R.Allowed s (v,a)) :
    Integrable (fun D => V (R.nextState s (v,a) D)) R.day :=
  R.integrable_on_day (R.continuous_after hv (fun _ => R.fixed_next ha hs hu))

def forced (h a β : ℝ) (V : R.State L → ℝ) (q : R.Pair L) :=
  R.dp h β (R.fixedTest a V) q.1 (q.2.1,min a (R.back q.1))

def fixedOp (h a β : ℝ) (V : R.State L → ℝ) := R.minAt (R.forced h a β V)

theorem cont_forced (h β : ℝ) (ha : a ≤ 0) (hv : ContinuousOn V (R.fixedSet L a)) :
    ContinuousOn (R.forced h a β V) (R.restricted L) := by
  refine (R.dp_continuous h β (R.cont_fixedTest ha hv)).comp
    (f := fun q : R.Pair L => (q.1,q.2.1,min a (R.back q.1))) (by fun_prop) ?_
  exact fun _ hq => ⟨hq.1,hq.2.1.change_p (min_le_right _ _)⟩

theorem fixed_dp (h β : ℝ) (V : R.State L → ℝ) (ha : a ≤ 0)
    (hs : s ∈ R.fixedSet L a) (hu : R.Allowed s (v,a)) :
    R.dp h β (R.fixedTest a V) s (v,a) = R.dp h β V s (v,a) := by
  unfold dp
  exact congrArg (fun x => _ + β*x) (integral_congr_ae
    (R.day_ae.mono fun _ hd => R.fixedTest_eq V (R.fixed_next ha hs hu hd)))

theorem forced_eq (h β : ℝ) (V : R.State L → ℝ) (ha : a ≤ 0)
    (hs : s ∈ R.fixedSet L a) {b : R.Action} (hb : R.CompactChoice s b) :
    R.forced h a β V (s,b) = R.dp h β V s (b.1,a) := by
  simpa only [forced,min_eq_left hs.2.1] using R.fixed_dp h β V ha hs (hb.1.change_p hs.2.1)

theorem fixed_choice (ha : -R.LA L < a) (hv : R.Allowed s (v,a)) : R.CompactChoice s (v,a) :=
  ⟨hv,(min_le_right _ _).trans (by rw [neg_mul]; exact ha.le)⟩

theorem fixed_opt (h β : ℝ) (ha : a ∈ Ioo (-R.LA L) 0) (hv : ContinuousOn V (R.fixedSet L a)) :
    ∃ f : R.State L → R.Vec, Measurable f ∧ ∀ s ∈ R.fixedSet L a, R.Allowed s (f s,a) ∧
      R.fixedOp h a β V s = R.dp h β V s (f s,a) := by
  obtain ⟨f,hm,he⟩ := R.measurable_choice (R.cont_forced h β ha.2.le hv).lowerSemicontinuousOn
  refine ⟨fun s => (f s).1,hm.fst,fun s hs =>
    ⟨(he s hs.1).1.1.change_p hs.2.1,?_⟩⟩
  exact (R.minAt_eq (F := R.forced h a β V) (he _ hs.1).1 (he _ hs.1).2).trans
    (R.forced_eq _ _ _ ha.2.le hs (he _ hs.1).1)

theorem fixed_stage (h β : ℝ) (ha : a ∈ Ioo (-R.LA L) 0) (hv : ContinuousOn V (R.fixedSet L a)) :
    R.FStep h a β (R.fixedOp h a β V) V := by
  obtain ⟨f,_,he⟩ := R.fixed_opt h β ha hv
  refine ⟨hv,fun s hs v hu => ?_,fun s hs => ⟨_,he s hs⟩⟩
  have hc := R.fixed_choice ha.1 hu
  exact ((R.minAt_spec (R.cont_forced h β ha.2.le hv).lowerSemicontinuousOn hs.1).1 _ hc).trans_eq
    (R.forced_eq _ _ _ ha.2.le hs hc)

end OWMR.Retail
