module

public import Solution.Selection

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {X Y : Type} [MetricSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
  {G : Set (X × Y)} {F : X × Y → ℝ}

structure RegularObjective (G : Set (X × Y)) (F : X × Y → ℝ) : Prop where
  closed : IsClosed G
  lsc : LowerSemicontinuousOn F G
  bounded : ∀ K : Set X, IsCompact K → ∃ B, ∀ s ∈ K, ∀ a, (s,a) ∈ G → ‖a‖ ≤ B

namespace RegularObjective
variable (H : RegularObjective G F)
include H

omit [ProperSpace Y] in
theorem level (b : ℝ) : IsClosed (G ∩ F ⁻¹' Iic b) := by
  obtain ⟨v,hv,e⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp H.lsc b
  rw [e]
  exact H.closed.inter hv

theorem compact (x : X) : IsCompact {a | (x,a) ∈ G} := by
  obtain ⟨B,hB⟩ := H.bounded _ (isCompact_singleton (x := x))
  exact (isCompact_closedBall (0:Y) B).of_isClosed_subset
    (H.closed.preimage (continuous_const.prodMk continuous_id))
    fun a ha => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hB x rfl _ ha)

theorem subseq {x : ℕ → X} {s : X} {u : ℕ → Y}
    (hx : Tendsto x atTop (𝓝 s)) (hu : ∀ n, (x n,u n) ∈ G) :
    ∃ a, (s,a) ∈ G ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) := by
  obtain ⟨B,hB⟩ := H.bounded _ hx.isCompact_insert_range
  obtain ⟨a,_,φ,hφ,hl⟩ := (isCompact_closedBall (0:Y) B).tendsto_subseq (x := u)
    (fun n => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact hB (x n) (.inr (mem_range_self n)) _ (hu n)))
  exact ⟨a,H.closed.mem_of_tendsto ((hx.comp hφ.tendsto_atTop).prodMk_nhds hl)
    (Eventually.of_forall fun n => hu _),φ,hφ,hl⟩

theorem projection {A : Set (X × Y)} (hA : IsClosed A) (hs : A ⊆ G) :
    IsClosed {s | ∃ a, (s,a) ∈ A} := by
  apply IsSeqClosed.isClosed
  intro x s hx hxs
  choose u hu using hx
  obtain ⟨a,_,φ,hφ,hl⟩ := H.subseq hxs (fun n => hs (hu n))
  exact ⟨a,hA.mem_of_tendsto ((hxs.comp hφ.tendsto_atTop).prodMk_nhds hl)
    (Eventually.of_forall fun n => hu _)⟩

theorem min_closed {C : Set Y} (hC : IsClosed C) {s : X}
    (hne : ∃ a, (s,a) ∈ G ∧ a ∈ C) :
    ∃ a, ((s,a) ∈ G ∧ a ∈ C) ∧ ∀ b, (s,b) ∈ G → b ∈ C → F (s,a) ≤ F (s,b) := by
  have hl : LowerSemicontinuousOn (fun a => F (s,a)) ({a | (s,a) ∈ G} ∩ C) :=
    H.lsc.comp (g := fun a => (s,a)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ha => ha.1)
  obtain ⟨a,ha,he⟩ := hl.exists_isMinOn (show ({a | (s,a) ∈ G} ∩ C).Nonempty from hne) ((H.compact s).inter_right hC)
  exact ⟨a,ha,fun _ hb hb' => he ⟨hb,hb'⟩⟩

theorem minimum {s : X} (hne : ∃ a, (s,a) ∈ G) :
    ∃ a, (s,a) ∈ G ∧ ∀ b, (s,b) ∈ G → F (s,a) ≤ F (s,b) := by
  simpa only [mem_univ,and_true,forall_true_left] using
    H.min_closed isClosed_univ (s := s) (by simpa only [mem_univ,and_true] using hne)

end RegularObjective
end OWMR.Retail
