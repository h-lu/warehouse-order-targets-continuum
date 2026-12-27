module

public import Solution.Moving

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a : R.Action}
  {h g : ℕ → ℝ} {v : ℕ → R.State L → ℝ} {W : R.State L → ℝ} {c r P B : ℝ}
  {M S K : ℝ → ℝ} {x : ℕ → R.State L} {b : ℕ → R.Action}

theorem Equation.choice {Y : R.State L → ℝ} (H : R.Equation r c Y P M S K) (hs : R.Reduced s)
    (ha : R.Optimal r c Y s a) : R.CompactChoice s a :=
  ⟨ha.1,(H.2.2.2.2 _ hs _ ha).1⟩

theorem Equation.exists_opt {Y : R.State L → ℝ} (H : R.Equation r c Y P M S K)
    (hs : R.Reduced s) : ∃ a, R.Optimal r c Y s a := by
  obtain ⟨f,hf⟩ := H.1.2.1.2
  exact ⟨_,hf.2 s hs⟩

theorem compact_limit (hx : Tendsto x atTop (𝓝 s)) (ha : Tendsto b atTop (𝓝 a))
    (hn : ∀ n, ∀ D ∈ R.box, R.nextState (x n) (b n) D ∈ R.compactStates L P B) :
    ∀ D ∈ R.box, R.nextState s a D ∈ R.compactStates L P B := by
  intro D hd
  exact (R.closed_states _ _ _).mem_of_tendsto
    ((R.cont_nextState.tendsto ((s,a),D)).comp
      ((hx.prodMk_nhds ha).prodMk_nhds tendsto_const_nhds)) (Eventually.of_forall fun n => hn n D hd)

namespace Moving

theorem restrictX (H : R.Moving L h g v P M S K r W)
    (hB : R.LargeBox L P M B) (hg : Tendsto g atTop (𝓝 c)) :
    R.RestrictedEquation r c W (R.compactStates L P B) := by
  refine ⟨H.cont.mono (fun _ hs => hs.1),fun s hs => ⟨fun a ha _ => ?_,?_⟩⟩
  · exact le_of_tendsto_of_tendsto
      (hg.add (H.uniform.point hs.1))
      (H.obj tendsto_const_nhds tendsto_const_nhds hs.1 ha (fun _ => ⟨hs.1,ha⟩))
      (Eventually.of_forall fun n => ((H.eqn n).1.2.1.1 _ hs.1 _ ha).2)
  · choose u hu using fun n => (H.eqn n).exists_opt hs.1
    obtain ⟨a,ha,j,hj,hl⟩ := (R.choice_compact hs.1).tendsto_subseq (x := u)
      (fun n => (H.eqn n).choice hs.1 (hu n))
    obtain ⟨d,hd,ho⟩ := (H.seq hj.tendsto_atTop).pair tendsto_const_nhds hl
      (fun n => ⟨hs.1,hu _⟩)
    have he := tendsto_nhds_unique hd (hg.comp hj.tendsto_atTop)
    subst d
    exact ⟨a,ho,R.compact_limit tendsto_const_nhds hl
      (fun n _ hd => R.compact_next (H.eqn _) hB hs (hu _) hd)⟩

theorem to_boundary (H : R.Moving L h g v P M S K (R.threshold L) W)
    (hi : R.Interior L) (hB : R.LargeBox L P M B)
    (hx : Tendsto x atTop (𝓝 s)) (ha : Tendsto b atTop (𝓝 a))
    (hn : ∀ n, x n ∈ R.compactStates L P B ∧ R.Optimal (h n) (g n) (v n) (x n) (b n))
    {F : ℕ → R.State L → ℝ} (hf : R.FiniteValues (R.threshold L) 1 F) :
    R.Optimal (R.threshold L) (R.receipt L (R.threshold L) (R.edge L))
      (R.boundaryValue F) s a := by
  obtain ⟨c,hg,ho⟩ := H.pair hx ha fun n => ⟨(hn n).1.1,(hn n).2⟩
  have hs := (R.closed_states _ P B).mem_of_tendsto hx (Eventually.of_forall fun n => (hn n).1)
  have hx' := R.compact_limit hx ha fun n _ hd =>
    R.compact_next (H.eqn n) hB (hn n).1 (hn n).2 hd
  have hR := H.restrictX hB hg
  obtain ⟨he,k,hk⟩ := hi.boundary_unique hf (H.eqn 0).2.2.1 hB.radius hR
  have ht : ContinuousOn (R.boundaryValue F) (R.compactStates L P B) :=
    (hi.boundary_cont hf).mono (fun _ ht => ht.1)
  have hle := (R.objective_difference (R.threshold L) ht hR.1 hx' (k := -k)
    (fun y hy => by rw [hk y hy]; linarith)).1
  have hu := (hi.boundary_spec hf hs.1 ho.1).1
  exact ⟨ho.1,le_antisymm hu (by linarith [ho.2,hk _ hs])⟩

end Moving
end OWMR.Retail
