module

public import Solution.BoundaryValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action}
  {h g : ℕ → ℝ} {v : ℕ → R.State L → ℝ} {W : R.State L → ℝ} {c r P : ℝ}
  {M S K : ℝ → ℝ} {x : ℕ → R.State L} {b : ℕ → R.Action}

theorem rate_cost (hr : r ∈ Ioo 0 R.Hmin) (ht : Tendsto h atTop (𝓝 r))
    (hx : Tendsto x atTop (𝓝 s)) (ha : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun n => R.cost (h n) (x n) (b n)) atTop (𝓝 (R.cost r s a)) := by
  simp only [cost,R.allocation_identity]
  refine (tendsto_finsetSum _ (fun i _ => ?_)).add (ht.mul
    ((tendsto_finsetSum _ (fun i _ => tendsto_pi_nhds.mp ha.fst_nhds i)).sub
      ((R.cont_front.tendsto s).comp hx)))
  exact ((R.cont_Gi i).tendsto _).comp (((R.u_at i hr).tendsto.comp ht).sub
    (tendsto_pi_nhds.mp ha.fst_nhds i))

theorem choice_subseq (hx : Tendsto x atTop (𝓝 s))
    (hb : ∀ n, R.CompactChoice (x n) (b n)) :
    ∃ a, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (b ∘ j) atTop (𝓝 a) := by
  obtain ⟨B,hB⟩ := hx.norm.bddAbove_range
  obtain ⟨a,_,j,hj,ha⟩ := (isCompact_closedBall (0 : R.Action)
    (max B (R.LA L))).tendsto_subseq (x := b) (fun n => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (R.choice_norm (hb n)).trans (max_le_max (hB (mem_range_self n)) le_rfl)))
  exact ⟨a,j,hj,ha⟩

/-- Along any rates for which both the values and rates converge, leave
the gains undetermined until testing a convergent pair. -/
structure Moving (L : ℕ+) (h g : ℕ → ℝ) (v : ℕ → R.State L → ℝ) (P : ℝ)
    (M S K : ℝ → ℝ) (r : ℝ) (W : R.State L → ℝ) : Prop where
  interior : r ∈ Ioo 0 R.Hmin
  rate : Tendsto h atTop (𝓝 r)
  eqn : ∀ n, R.Equation (h n) (g n) (v n) P M S K
  cont : ContinuousOn W {s | R.Reduced s}
  uniform : OnBounds {s | R.Reduced s} v W

namespace Moving
variable {R}

theorem seq (H : R.Moving L h g v P M S K r W)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    R.Moving L (h ∘ j) (g ∘ j) (v ∘ j) P M S K r W :=
  ⟨H.interior,H.rate.comp hj,fun _ => H.eqn _,H.cont,H.uniform.seq hj⟩

theorem obj (H : R.Moving L h g v P M S K r W)
    (hx : Tendsto x atTop (𝓝 s)) (ha : Tendsto b atTop (𝓝 a))
    (hs : R.Reduced s) (hb : R.Allowed s a)
    (hn : ∀ n, R.Reduced (x n) ∧ R.Allowed (x n) (b n)) :
    Tendsto (fun n => R.objective (h n) (v n) (x n) (b n)) atTop (𝓝 (R.objective r W s a)) :=
  (R.rate_cost H.interior H.rate hx ha).add (R.next_limit (R.closed_reduced L) H.uniform
    (fun n => R.local_continuous (H.eqn n).2.2.2.1) H.cont
    (q := (s,a)) (x := fun n => (x n,b n)) (fun _ hd => R.next_reduced hs hb hd)
      (fun n _ hd => R.next_reduced (hn n).1 (hn n).2 hd) (hx.prodMk_nhds ha))

theorem pair (H : R.Moving L h g v P M S K r W)
    (hx : Tendsto x atTop (𝓝 s)) (ha : Tendsto b atTop (𝓝 a))
    (hn : ∀ n, R.Reduced (x n) ∧ R.Optimal (h n) (g n) (v n) (x n) (b n)) :
    ∃ c, Tendsto g atTop (𝓝 c) ∧ R.Optimal r c W s a := by
  have hG n := And.intro (hn n).1 (hn n).2.1
  obtain ⟨hs,hb⟩ : R.Reduced s ∧ R.Allowed s a := (R.closed_reduced_graph L).mem_of_tendsto
    (hx.prodMk_nhds ha) (Eventually.of_forall hG)
  have he := (H.obj hx ha hs hb hG).sub (H.uniform.variable_point H.cont
    (fun n => (hn n).1) hs hx)
  exact ⟨_,he.congr' (Eventually.of_forall fun n => by
    rw [← (hn n).2.2,add_sub_cancel_right]),hb,sub_add_cancel _ _⟩

end Moving
end OWMR.Retail
