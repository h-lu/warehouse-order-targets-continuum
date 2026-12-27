module

public import Solution.ClipAction

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ} {ξ : R.Stock L} {π π' : R.Policy L z}
  {S : Set ℝ}

def Clips (h : ℝ) (ξ : R.Stock L) (π π' : R.Policy L z) : Prop :=
  ∀ ω t, (R.transformed h ξ π' ω t).2 =
    R.clipAction (R.transformed h ξ π' ω t).1 (R.transformed h ξ π ω t).2

theorem clip_v (hc : R.Clips h ξ π π') (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) (i : Fin R.n) :
    (R.transformed h ξ π' ω t).2.1 i = max ((R.transformed h ξ π ω t).2.1 i)
      (min ((R.transformed h ξ π' ω t).1.1 i) 0) := by rw [hc]; rfl

theorem clip_v_le (hc : R.Clips h ξ π π') (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.transformed h ξ π ω t).2.1 ≤ (R.transformed h ξ π' ω t).2.1 := by
  rw [hc]
  exact fun _ => le_max_left _ _

theorem clip_p (hc : R.Clips h ξ π π') (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.transformed h ξ π' ω t).2.2 = (R.transformed h ξ π ω t).2.2 := by rw [hc]; rfl

theorem clip_state (hc : R.Clips h ξ π π') (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.transformed h ξ π' ω t).1.2 = (R.transformed h ξ π ω t).1.2 ∧
    (R.transformed h ξ π ω t).1.1 ≤ (R.transformed h ξ π' ω t).1.1 := by
  induction t with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ t ih =>
    rw [R.transformed_step,R.transformed_step]
    constructor
    · simp only [nextState, ih.1, R.clip_p hc]
    · exact add_le_add_left (R.clip_v_le hc ω t) _

theorem clip_order (hc : R.Clips h ξ π π') (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    R.order (R.transformed h ξ π' ω t).1 (R.transformed h ξ π' ω t).2 =
      R.order (R.transformed h ξ π ω t).1 (R.transformed h ξ π ω t).2 := by
  rw [order,order,back,back,(R.clip_state hc ω t).1,R.clip_p hc]

theorem clip_capped (hc : R.Clips h ξ π π') {ω : z.Ω × (ℕ → R.Vec)} {t : ℕ}
    (ha : R.Capped (R.transformed h ξ π ω t).1 (R.transformed h ξ π ω t).2) :
    R.Capped (R.transformed h ξ π' ω t).1 (R.transformed h ξ π' ω t).2 := by
  have he := R.clip_state hc ω t
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [front,he.1]
    exact ha.1.1.trans (Finset.sum_le_sum fun i _ => R.clip_v_le hc ω t i)
  · rw [back,he.1,R.clip_p hc]
    exact ha.1.2
  · intro i
    rw [R.clip_v hc]
    exact max_le ((ha.2 i).trans (he.2 i)) (min_le_left _ _)

theorem clip_admissible (hc : R.Clips h ξ π π') (hπ : R.Admissible S ξ π) :
    R.Admissible S ξ π' := by
  apply R.admissible_transformed h
  filter_upwards [hπ] with ω hω
  intro t
  refine ⟨R.clip_capped hc (R.capped_encode h (hω t).1),?_⟩
  rw [R.clip_order hc,R.clip_p hc]
  simp only [transformed,R.order_encode,R.encode_back,sub_sub_cancel]
  exact (hω t).2

theorem clip_cost (hh : h ∈ R.rates) (hc : R.Clips h ξ π π')
    (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    let sa := R.transformed h ξ π ω t
    let sb := R.transformed h ξ π' ω t
    let x := R.run ξ π ω t
    let y := R.run ξ π' ω t
    R.shifted h y.1 y.2 - R.shifted h x.1 x.2 =
      ∑ i, (R.phi h i (sb.2.1 i) - R.phi h i (sa.2.1 i)) ∧
    R.shifted h y.1 y.2 ≤ R.shifted h x.1 x.2 := by
  have he (ρ : R.Policy L z) :
      R.shifted h (R.run ξ ρ ω t).1 (R.run ξ ρ ω t).2 =
        R.cost h (R.transformed h ξ ρ ω t).1 (R.transformed h ξ ρ ω t).2 :=
    R.shifted_cost h _ _
  dsimp only
  rw [he π',he π,cost,cost,allocationCost,allocationCost,front,front,
    (R.clip_state hc ω t).1, Finset.sum_sub_distrib]
  refine ⟨by ring, sub_le_sub_right (add_le_add_right (Finset.sum_le_sum ?_) _) _⟩
  intro i _
  rw [R.clip_v hc]
  exact R.phi_clip hh _ _ _

end OWMR.Retail
