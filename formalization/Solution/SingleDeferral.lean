module

public import Solution.DeferredEnd

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

namespace DeferBounds
variable {c B : ℝ} (G : R.DeferBounds h κ γ c B C)
  (H : R.JointRun u) (hf : ∀ j, (u j).1.1.1 ∈ C.bandSet ∧ (u j).1.1.2 = C.f (u j).1.1.1)
include G H hf

theorem single (t : ℕ) : R.Deferral h κ γ u t (R.deferred κ γ {t} u) := by
  let k := t+(L:ℕ)
  let e := R.defers κ γ {t} u
  have he := G.within H (G.sizes {t} u)
  have ht := he t
  rw [R.defers_single,ite_eq_left rfl] at ht
  have hk := R.arrival_single κ γ u t
  refine ⟨ht.1,ht.2,R.altered_init _ _ _,fun j => ?_,
    fun j hj => H.mid.unchanged (R.except_single κ γ u hj) h,
    fun j hj => H.restored _ _ (by simpa using hj),?_,?_⟩
  · simp only [deferred,restore,R.altered_order,R.defers_single,R.previous_single]
  · have hv := H.mid.cuts_range e k
    refine ⟨_,hv.1,hv.2,?_,rfl,?_,R.repay_single κ γ u t H⟩
    · exact (H.mid.cuts_total he k).trans (by rw [hk])
    exact (R.altered_front _ _ _ _).trans (by rw [hk])
  · have hp := G.charge H (G.sizes {t} u) k (hf k).1 (hf k).2
    dsimp only at hp
    rw [hk] at hp
    exact hp

end DeferBounds

theorem arriving_sum (R : Retail) (κ γ : ℝ) (S : Finset ℕ) (u : R.Joint L)
    {N : ℕ} (hs : ∀ t ∈ S, t+(L:ℕ)+2 ≤ N) :
    (∑ j ∈ Finset.range N, arriving L (R.defers κ γ S u) j) =
      γ * ∑ t ∈ S, R.discrepancy κ u t := by
  let g := fun t => t+(L:ℕ)
  have hsub : S.image g ⊆ Finset.range N := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by unfold g; have := hs t ht; omega)
  rw [← Finset.sum_subset hsub (fun j _ hj =>
    R.arriving_defers κ γ S u fun t ht he => hj (Finset.mem_image.mpr ⟨t,ht,he⟩)),
    Finset.sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he),Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht => by simp [g,defers,ht]

end OWMR.Retail
