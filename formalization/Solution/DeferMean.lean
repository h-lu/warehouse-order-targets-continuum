module

public import Solution.RunCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

  {c B : ℝ} {N : ℕ} {S : Finset ℕ}

theorem Coupled.first (hq : R.Coupled Q) : R.RunLaw Q R.one :=
  ⟨R.measurable_one,hq.2.1⟩

theorem Coupled.second (hq : R.Coupled Q) : R.RunLaw Q R.twoPlans :=
  ⟨R.measurable_two,hq.2.2⟩

namespace DeferBounds
variable (G : R.DeferBounds h κ γ c B C)
include G

theorem run (hq : R.Coupled Q) (S : Finset ℕ) :
    R.RunLaw Q (R.deferred κ γ S) :=
  ⟨(G.causal hq S).1,(G.causal hq S).2.1⟩

theorem expect (hh : h ∈ R.rates) (hq : R.Coupled Q) (hf : R.Reference C Q)
    (hs : ∀ t ∈ S, t+(L:ℕ)+2 ≤ N)
    (h₁ : Integrable (fun u => R.pathSum h (R.one u) N) Q)
    (h₂ : Integrable (fun u => R.pathSum h (R.twoPlans u) N) Q) :
    Integrable (fun u => R.pathSum h (R.deferred κ γ S u) N) Q ∧
    (∫ u, R.pathSum h (R.deferred κ γ S u) N ∂Q) +
      h*γ*(∑ t ∈ S, ∫ u, R.discrepancy κ u t ∂Q) ≤
      ((∫ u, R.pathSum h (R.one u) N ∂Q) + ∫ u, R.pathSum h (R.twoPlans u) N ∂Q)/2 := by
  have := hq.1.1
  have H := G.run hq S
  have he := (hq.runs.and hf).mono fun _ hw => G.many hw.1 hw.2 hs
  have hav := (h₁.add h₂).div_const 2
  have hi : Integrable (fun u => R.pathSum h (R.deferred κ γ S u) N) Q := by
    refine hav.mono' (H.meas_sum h N).aestronglyMeasurable ?_
    filter_upwards [H.sum_nonneg hh N,he] with u hn hu
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hh.1.le G.pos.le)
      (Finset.sum_nonneg fun j _ => (R.discrepancy_mem κ u j).1))).trans hu
  have hi' : Integrable (fun u => ∑ t ∈ S, R.discrepancy κ u t) Q :=
    integrable_finsetSum _ fun t _ => R.discrepancy_integrable _ _
  refine ⟨hi,?_⟩
  rw [← integral_finsetSum S (fun t _ => R.discrepancy_integrable κ t),← integral_const_mul,
    ← integral_add hi (hi'.const_mul _),← integral_add h₁ h₂,← integral_div]
  exact integral_mono_ae (hi.add (hi'.const_mul _)) hav he

end DeferBounds
end OWMR.Retail
