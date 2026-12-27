module

public import Solution.Ascoli

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem discounts_exist :
    ∃ β : ℕ → ℝ, StrictMono β ∧ (∀ n, β n ∈ Ico (1/2:ℝ) 1) ∧ Tendsto β atTop (𝓝 1) := by
  obtain ⟨u,hu,hb,ht⟩ := exists_seq_strictMono_tendsto (1:ℝ)
  obtain ⟨j,hj⟩ := (tendsto_const_nhds.eventually_lt ht (show (1/2:ℝ)<1 by norm_num)).exists
  exact ⟨fun n => u (n+j),fun _ _ h => hu (Nat.add_lt_add_right h j),fun n =>
    ⟨hj.le.trans (hu.monotone (Nat.le_add_left j n)),hb _⟩,ht.comp (tendsto_add_atTop_nat _)⟩

variable {E : Type} [NormedAddCommGroup E] {X : Set E} {f : ℕ → E → ℝ} {g : E → ℝ}

def OnBounds (X : Set E) (f : ℕ → E → ℝ) (g : E → ℝ) : Prop :=
  ∀ B ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ X, ‖x‖ ≤ B → |f n x - g x| < ε

namespace OnBounds

theorem seq (H : OnBounds X f g) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    OnBounds X (f ∘ j) g := fun B ε he => hj.eventually (H B ε he)

theorem point (H : OnBounds X f g) {x} (hx : x ∈ X) :
    Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [H ‖x‖ ε hε] with n hn
  exact hn x hx le_rfl

theorem variable_point (H : OnBounds X f g) (hc : ContinuousOn g X) {x : ℕ → E} {s : E}
    (hx : ∀ n, x n ∈ X) (hs : s ∈ X) (ht : Tendsto x atTop (𝓝 s)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (g s)) := by
  obtain ⟨B,hB⟩ := ht.norm.bddAbove_range
  have he : Tendsto (fun n => f n (x n) - g (x n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [H B ε hε] with n hn
    rw [dist_zero_right,Real.norm_eq_abs]
    exact hn _ (hx n) (hB (mem_range_self _))
  simpa using he.add (along hc hs hx ht)

theorem bounded [ProperSpace E] (H : OnBounds X f g) (hg : ContinuousOn g X)
    (hX : IsClosed X) {B : ℝ} (hf : ∀ n, ContinuousOn (f n) X) :
    ∃ C, ∀ n, ∀ x ∈ X, ‖x‖ ≤ B → ‖f n x‖ ≤ C := by
  let A := X ∩ Metric.closedBall 0 B
  have hc : IsCompact A := (isCompact_closedBall _ _).inter_left hX
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn (hg.mono inter_subset_left)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H B 1 one_pos)
  choose k hk using fun n => hc.exists_bound_of_continuousOn ((hf n).mono inter_subset_left)
  obtain ⟨M,hM⟩ := (Finset.finite_toSet (Finset.range N) |>.image k).bddAbove
  refine ⟨max M (1+K), fun n x hx hb => ?_⟩
  have ha : x ∈ A := ⟨hx,Metric.mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  rcases lt_or_ge n N with hn|hn
  · exact (hk n x ha).trans ((hM ⟨n,Finset.mem_range.mpr hn,rfl⟩).trans (le_max_left _ _))
  · exact le_max_of_le_right (by
      have hl := norm_sub_norm_le (f n x) (g x)
      rw [Real.norm_eq_abs (f n x - _)] at hl
      linarith [hK x ha,hN n hn x hx hb])

theorem convex [NormedSpace ℝ E] (H : OnBounds X f g) (hf : ∀ n, ConvexOn ℝ X (f n)) :
    ConvexOn ℝ X g := by
  refine ⟨(hf 0).1,?_⟩
  intro x hx y hy u v hu hv he
  exact le_of_tendsto_of_tendsto (H.point ((hf 0).1 hx hy hu hv he))
    ((tendsto_const_nhds.mul (H.point hx)).add (tendsto_const_nhds.mul (H.point hy)))
    (Eventually.of_forall fun n => (hf n).2 hx hy hu hv he)

end OnBounds

end OWMR.Retail
