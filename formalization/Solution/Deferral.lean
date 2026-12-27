module

public import Solution.SingleDeferral

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

theorem DeferBounds.many {c B : ℝ} (G : R.DeferBounds h κ γ c B C) (H : R.JointRun u)
    (hf : ∀ j, (u j).1.1.1 ∈ C.bandSet ∧ (u j).1.1.2 = C.f (u j).1.1.1)
    {S : Finset ℕ} {N : ℕ} (hs : ∀ t ∈ S, t+(L:ℕ)+2 ≤ N) :
    R.pathSum h (R.deferred κ γ S u) N + h * γ * (∑ t ∈ S, R.discrepancy κ u t) ≤
      (R.pathSum h (R.one u) N + R.pathSum h (R.twoPlans u) N)/2 := by
  have he := Finset.sum_le_sum (s := Finset.range N) (fun j _ =>
    G.charge H (G.sizes S u) j (hf j).1 (hf j).2)
  dsimp only [meanCharge] at he
  rw [Finset.sum_add_distrib,← Finset.mul_sum,R.arriving_sum κ γ S u hs,
    ← mul_assoc,← Finset.sum_div,Finset.sum_add_distrib] at he
  exact he

theorem deferral_proof (R : Retail) : R.deferralGoal := by
  intro hd L h C H κ hκ
  obtain ⟨γ,c,B,G⟩ := H.defer_bounds hd hκ
  refine ⟨γ,G.pos,G.small,fun Q hq hf => ⟨fun t =>
    ⟨_,G.causal hq {t},?_⟩,fun N j _ => ?_⟩⟩
  · filter_upwards [hq.runs,hf] with u hu he
    exact G.single hu he t
  · dsimp only
    let S := (Finset.range N).filter fun t => t % ((L:ℕ)+2) = j ∧ t+(L:ℕ)+2 ≤ N
    have hs : ∀ t ∈ S, t+(L:ℕ)+2 ≤ N := fun _ ht => (Finset.mem_filter.mp ht).2.2
    refine ⟨_,G.causal hq S,?_⟩
    filter_upwards [hq.runs,hf] with u hu he
    exact ⟨R.altered_init _ _ _,congrArg Prod.fst (hu.restored κ γ hs),G.many hu he hs⟩

end OWMR.Retail
