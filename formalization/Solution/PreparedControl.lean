module

public import Solution.Limiting

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {s : R.State L}
  {a : R.Action} {D : R.Vec}

theorem closed_band (R : Retail) (L : ℕ+) (P B δ : ℝ) : IsClosed (R.band L P B δ) := by
  unfold band
  simp only [ofPred_and,ofPred_forall]
  exact (R.closed_states _ _ _).inter ((isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun _ =>
      isClosed_le (R.cont_front.sub continuous_const) (by fun_prop)))

theorem band_sub (R : Retail) (L : ℕ+) (P B δ : ℝ) :
    R.band L P B δ ⊆ R.compactStates L P B := fun _ hs => hs.1

theorem band_closed_limit (R : Retail) {L : ℕ+} {P B δ : ℝ} {d : ℕ → ℝ}
    {x : ℕ → R.State L} {s : R.State L} (hx : Tendsto x atTop (𝓝 s))
    (hd : Tendsto d atTop (𝓝 δ)) (hm : ∀ n, x n ∈ R.band L P B (d n)) :
    s ∈ R.band L P B δ := by
  refine ⟨(R.closed_states _ _ _).mem_of_tendsto hx (Eventually.of_forall fun n => (hm n).1),
    fun j => ?_,fun i => ?_⟩
  · exact le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hx.snd_nhds j)
      (tendsto_const_nhds.add hd) (Eventually.of_forall fun n => (hm n).2.1 j)
  · exact le_of_tendsto_of_tendsto (((R.cont_front.tendsto _).comp hx).sub hd)
      (tendsto_pi_nhds.mp hx.fst_nhds i) (Eventually.of_forall fun n => (hm n).2.2 i)

namespace Prepared

variable (H : R.Prepared h C)
include H

theorem rate : h ∈ R.rates := H.1
theorem eqn : R.Equation h C.c C.V C.pbar C.M C.S C.K := H.2.1
theorem verified : R.VerifiedValue h C.c C.V := H.2.2.1
theorem selector : R.Selector h C.c C.V C.f := H.2.2.2.1
theorem large : R.LargeBox L C.pbar C.M C.radius := H.2.2.2.2
theorem ppos : 0 < C.pbar := H.eqn.2.2.1
theorem bellman : R.Bellman h C.c C.V := H.eqn.1.2.1
theorem convex : ConvexOn ℝ {s | R.Reduced s} C.V := H.eqn.1.2.2.2.1
theorem cont : ContinuousOn C.V {s | R.Reduced s} := R.local_continuous H.eqn.2.2.2.1
theorem opt (hs : R.Reduced s) : R.Optimal h C.c C.V s (C.f s) := H.selector.2 _ hs
theorem feasible (hs : R.Reduced s) : R.Allowed s (C.f s) := (H.opt hs).1
theorem compact : IsCompact C.X := (R.compact_box H.ppos H.large.radius).1
theorem nonempty : C.X.Nonempty := (R.compact_box H.ppos H.large.radius).2
theorem norm (hs : s ∈ C.X) : ‖s‖ ≤ C.radius := R.box_norm H.ppos H.large.radius hs
theorem inv (hs : s ∈ C.X) (ha : R.Optimal h C.c C.V s a) (hd : D ∈ R.box) :
    R.nextState s a D ∈ C.X := R.compact_next H.eqn H.large hs ha hd
theorem update (hs : s ∈ C.X) (hd : D ∈ R.box) : C.update s D ∈ C.X :=
  H.inv hs (H.opt hs.1) hd
theorem bandCompact : IsCompact C.bandSet :=
  H.compact.of_isClosed_subset (R.closed_band _ _ _ _) (R.band_sub _ _ _ _)

end Prepared

end OWMR.Retail
