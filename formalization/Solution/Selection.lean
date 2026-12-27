module

public import Solution.Choice

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open TopologicalSpace Metric

/-- Approximate a nonempty closed set by measurable choices in a countable dense set.
At each refinement we retain proximity to the preceding point. -/
theorem select_closed {X Y : Type} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [Nonempty Y] (K : X → Set Y)
    (hne : ∀ x, (K x).Nonempty) (hc : ∀ x, IsClosed (K x))
    (hm : ∀ C : Set Y, IsClosed C → MeasurableSet {x | (K x ∩ C).Nonempty}) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, f x ∈ K x := by
  classical
  let d := denseSeq Y
  let r := fun n : ℕ => (1/2:ℝ)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  let A := fun n => {f : X → Y // Measurable f ∧ ∀ x, (K x ∩ closedBall (f x) (r n)).Nonempty}
  have init : Nonempty (A 0) := by
    let P := fun x i => (K x ∩ closedBall (d i) (r 0)).Nonempty
    have he (x) : ∃ i, P x i := by
      obtain ⟨y,hy⟩ := hne x
      obtain ⟨i,hi⟩ := (denseRange_denseSeq Y).exists_dist_lt y (hr 0)
      exact ⟨i,y,hy,mem_closedBall.mpr hi.le⟩
    exact ⟨⟨fun x => d (Nat.find (he x)),(measurable_of_countable d).comp
      (measurable_find he (fun i => hm _ isClosed_closedBall)),fun x => Nat.find_spec (he x)⟩⟩
  have step (n) (f : A n) :
      ∃ g : A (n+1), ∀ x, dist (f.val x) (g.val x) ≤ 2 * r n := by
    let P := fun x i => (K x ∩ closedBall (d i) (r (n+1))).Nonempty ∧
      dist (f.val x) (d i) ≤ 2 * r n
    have he (x) : ∃ i, P x i := by
      obtain ⟨y,hy,hb⟩ := f.property.2 x
      obtain ⟨i,hi⟩ := (denseRange_denseSeq Y).exists_dist_lt y (hr (n+1))
      refine ⟨i,⟨y,hy,mem_closedBall.mpr hi.le⟩, (dist_triangle _ y _).trans ?_⟩
      have hj := mem_closedBall.mp hb
      rw [dist_comm] at hj
      change dist y (d i) < (1/2:ℝ)^(n+1) at hi
      rw [pow_succ] at hi
      linarith [hr n, show (1/2:ℝ)^n = r n from rfl]
    refine ⟨⟨fun x => d (Nat.find (he x)),(measurable_of_countable d).comp
      (measurable_find he (fun i => (hm _ isClosed_closedBall).inter
        (measurableSet_le (f.property.1.dist measurable_const) measurable_const))),
      fun x => (Nat.find_spec (he x)).1⟩,fun x => (Nat.find_spec (he x)).2⟩
  let a : ∀ n, A n := Nat.rec init.some (fun n f => (step n f).choose)
  have ht (x) : ∃ y, Tendsto (fun n => (a n).val x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
      fun n => (step n (a n)).choose_spec x)
  choose f hf using ht
  refine ⟨f,measurable_of_tendsto_metrizable (f := fun n => (a n).val)
    (fun n => (a n).property.1) (tendsto_pi_nhds.mpr hf),fun x => ?_⟩
  choose u hu using fun n => (a n).property.2 x
  have h0 : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 := h0.add (tendsto_iff_dist_tendsto_zero.mp (hf x))
  rw [add_zero] at h1
  refine (hc x).mem_of_tendsto (f := u) (tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ => dist_nonneg) (fun n => (dist_triangle _ ((a n).val x) _).trans
        (add_le_add (mem_closedBall.mp (hu n).2) le_rfl)))) (Eventually.of_forall fun n => (hu n).1)

end OWMR.Retail
