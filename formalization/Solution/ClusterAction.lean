module

public import Solution.RateLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem seq_eventually {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → Prop}
    (h : ∀ a : ℕ → ι, Tendsto a atTop l → (∀ n, ¬ p (a n)) → False) :
    ∀ᶠ i in l, p i := by
  by_contra hf
  obtain ⟨a,ha,hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  exact h a ha hf

theorem subseq_criterion {X : Type} [TopologicalSpace X] {x : ℕ → X} {s : X}
    (h : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ Tendsto (x ∘ k ∘ j) atTop (𝓝 s)) :
    Tendsto x atTop (𝓝 s) := by
  intro U hU
  refine seq_eventually (p := fun n => x n ∈ U) ?_
  intro k hk hf
  obtain ⟨j,_,hj⟩ := h k hk
  obtain ⟨n,hn⟩ := (hj.eventually hU).exists
  exact hf (j n) hn

variable {R : Retail} {L : ℕ+} {s : R.State L} {a : R.Action}
  {h : ℕ → ℝ} {g : ℝ → ℝ} {v : ℝ → R.State L → ℝ} {P B : ℝ}
  {M S K : ℝ → ℝ} {x : ℕ → R.State L} {b : ℕ → R.Action} {I : Set ℝ}

theorem Family.boundary (H : R.Family I g v P M S K) (hi : R.Interior L)
    (hB : R.LargeBox L P M B) (ht : Tendsto h atTop (𝓝 (R.threshold L)))
    (hx : Tendsto x atTop (𝓝 s)) (ha : Tendsto b atTop (𝓝 a))
    (hn : ∀ n, h n ∈ I ∧ x n ∈ R.compactStates L P B ∧
      R.Optimal (h n) (g (h n)) (v (h n)) (x n) (b n)) :
    a.2 = R.boundaryP s ∧
      (s ∈ R.band L P B 0 → a.1 = R.staticSplit (R.threshold L) (R.front s)) := by
  obtain ⟨W,hW,j,hj,hu⟩ := R.subseq_values (S := S) (K := K) (w := v ∘ h)
    (fun n => (H _ (hn n).1).1.2.2.2.1)
  have hm : R.Moving L (h ∘ j) ((g ∘ h) ∘ j) ((v ∘ h) ∘ j) P M S K (R.threshold L) W :=
    ⟨⟨hi.rate.1,hi.1⟩,ht.comp hj.tendsto_atTop,fun n => (H _ (hn (j n)).1).1,hW,hu⟩
  obtain ⟨F,hf⟩ := (R.finiteValue_proof L _ hi.rate 1 ⟨by norm_num,le_rfl⟩).2
  have ho := hm.to_boundary hi hB (hx.comp hj.tendsto_atTop) (ha.comp hj.tendsto_atTop)
    (fun _ => (hn _).2) hf
  have hs := (R.closed_states _ _ _).mem_of_tendsto hx (Eventually.of_forall fun n => (hn n).2.1)
  exact ⟨(hi.dispatch hf hs.1 ho).1,fun h => hi.boundary_split hf h ho⟩

theorem Family.action_subseq (H : R.Family I g v P M S K) (hi : R.Interior L)
    (hB : R.LargeBox L P M B) (ht : Tendsto h atTop (𝓝 (R.threshold L)))
    (hx : Tendsto x atTop (𝓝 s)) (hn : ∀ n, h n ∈ I ∧ x n ∈ R.compactStates L P B ∧
      R.Optimal (h n) (g (h n)) (v (h n)) (x n) (b n)) :
    ∃ a, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (b ∘ j) atTop (𝓝 a) ∧ a.2 = R.boundaryP s ∧
      (s ∈ R.band L P B 0 → a.1 = R.staticSplit (R.threshold L) (R.front s)) := by
  obtain ⟨a,j,hj,ha⟩ := R.choice_subseq hx (b := b) fun n =>
    (H _ (hn n).1).1.choice (hn n).2.1.1 (hn n).2.2
  exact ⟨a,j,hj,ha,H.boundary hi hB (ht.comp hj.tendsto_atTop)
    (hx.comp hj.tendsto_atTop) ha (fun _ => hn _)⟩

end OWMR.Retail
