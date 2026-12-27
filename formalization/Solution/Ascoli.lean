module

public import Solution.Local
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open TopologicalSpace

theorem compact_family {X : Type} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (f : ℕ → C(X,ℝ))
    (he : Equicontinuous (fun n => (f n : X → ℝ)))
    (hb : ∀ x, ∃ B : ℝ, ∀ n, |f n x| ≤ B) :
    ∃ g : C(X,ℝ), ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (f ∘ j) atTop (𝓝 g) := by
  let S := {K : Set X | IsCompact K}
  have : T0Space (UniformOnFun X ℝ S) := by
    refine ⟨fun x y h => (UniformOnFun.toFun S).injective (funext fun i => ?_)⟩
    exact (h.map (UniformOnFun.uniformContinuous_eval_of_mem ℝ S
      (mem_singleton i) isCompact_singleton).continuous).eq
  have hp : IsCompact (closure (range f)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := S)
      (F := fun g : C(X,ℝ) => (g : X → ℝ)) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
    · intro K _
      apply Equicontinuous.equicontinuousOn
      intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ,hδ,ha⟩ := Metric.equicontinuousAt_iff.mp (he x) ε hε
      refine ⟨δ,hδ,fun y hy => ?_⟩
      rintro ⟨_,n,rfl⟩
      exact ha y hy n
    · intro K _ x _
      obtain ⟨B,h⟩ := hb x
      refine ⟨Icc (-B) B,isCompact_Icc,?_⟩
      rintro _ ⟨n,rfl⟩
      exact abs_le.mp (h n)
  obtain ⟨g,_,j,hj,ht⟩ := hp.tendsto_subseq (x := f) fun n => subset_closure (mem_range_self n)
  exact ⟨g,j,hj,ht⟩

theorem local_equicontinuous {E : Type} [NormedAddCommGroup E] {X : Set E}
    {f : ℕ → E → ℝ} {K : ℝ → ℝ}
    (h : ∀ B, 0 ≤ B → 0 ≤ K B ∧ ∀ n s t, s ∈ X → t ∈ X → ‖s‖ ≤ B → ‖t‖ ≤ B →
      |f n s - f n t| ≤ K B * ‖s-t‖) :
    Equicontinuous (fun n => X.domRestrict (f n)) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let B := ‖x.val‖+1
  have hb : ‖x.val‖ ≤ B := le_add_of_nonneg_right zero_le_one
  obtain ⟨hk,hle⟩ := h B ((norm_nonneg _).trans hb)
  have hkp := add_pos_of_nonneg_of_pos hk one_pos
  refine ⟨min 1 (ε/(K B + 1)),lt_min one_pos (div_pos hε hkp),?_⟩
  intro y hy n
  rw [Subtype.dist_eq,dist_comm,dist_eq_norm] at hy
  have hy' : ‖y.val‖ ≤ B := by
    have := norm_sub_norm_le x.val y.val
    have h' := norm_sub_norm_le y.val x.val
    rw [norm_sub_rev] at h'
    unfold B
    linarith [(lt_min_iff.mp hy).1]
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hle n _ _ x.property y.property hb hy')
    (by linarith [(lt_div_iff₀ hkp).mp (lt_min_iff.mp hy).2,norm_nonneg (x.val-y.val)])

theorem converge_subseq {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    [SecondCountableTopology E] {X : Set E} (hc : IsClosed X)
    {f : ℕ → E → ℝ} {K : ℝ → ℝ}
    (h : ∀ B, 0 ≤ B → 0 ≤ K B ∧ ∀ n s t, s ∈ X → t ∈ X → ‖s‖ ≤ B → ‖t‖ ≤ B →
      |f n s - f n t| ≤ K B * ‖s-t‖)
    (hb : ∀ x ∈ X, ∃ B : ℝ, ∀ n, |f n x| ≤ B) :
    ∃ g : E → ℝ, ContinuousOn g X ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ B ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ X, ‖s‖ ≤ B → |f (j n) s - g s| < ε := by
  classical
  have := hc.locallyCompactSpace
  have he := local_equicontinuous h
  let F := fun n => (⟨X.domRestrict (f n),he.continuous n⟩ : C(X,ℝ))
  obtain ⟨g,j,hj,ht⟩ := compact_family F he (fun x => hb x x.property)
  let G := fun x => if h : x ∈ X then g ⟨x,h⟩ else 0
  have hg (x : X) : G x.val = g x := dite_eq_left x.property
  refine ⟨G,continuousOn_iff_continuous_domRestrict.mpr ?_,j,hj,?_⟩
  · rw [show X.domRestrict G = g from funext hg]
    exact g.continuous
  · intro B ε hε
    have hK := hc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall (0:E) B)
    have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht _ hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn s hs hB
    have h' := hn ⟨s,hs⟩ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hB))
    rw [dist_comm,Real.dist_eq,← hg] at h'
    exact h'

end OWMR.Retail
