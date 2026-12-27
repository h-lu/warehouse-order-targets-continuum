module

public import Solution.ThresholdEquivalent
public import Obligations.Simplex

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open ProbabilityTheory

variable {I J : Type} [Fintype I] [Fintype J]

/-- Flatten a finite table without changing the joint law. This applies both
to probability measures and to Lebesgue measure. -/
theorem uncurry_preserves (μ : I → J → Measure ℝ) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (fun x : I → J → ℝ => Function.uncurry x)
      (Measure.pi fun i => Measure.pi (μ i)) (Measure.pi fun p : I × J => μ p.1 p.2) := by
  have hm : Measurable (fun x : I → J → ℝ => Function.uncurry x) := by
    refine Measurable.of_eval fun p => ?_
    change Measurable (fun x : I → J → ℝ => x p.1 p.2)
    fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun x : I → J → ℝ => Function.uncurry x) ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi fun j => s (i,j)) := by
    ext x
    simp [Set.mem_pi]
  rw [h, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- Delete one entry and reinsert a small independent one. -/
theorem reinsert_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (f : I → X → ℝ) (hf : ∀ i, Measurable (f i))
    (hi : iIndepFun f μ) (i : I) (d δ : ℝ) :
    μ.real {x | (∑ j, f j x) ≤ d ∧ δ < f i x} * μ.real (f i ⁻¹' Iic (δ/2)) ≤
      μ.real {x | (∑ j, f j x) ≤ d - δ/2} := by
  classical
  let s := Finset.univ.erase i
  let g := ∑ j ∈ s, f j
  have hg (x : X) : g x + f i x = ∑ j, f j x := by
    simp [g,s,Finset.sum_apply]
  have h : IndepFun g (f i) μ := hi.indepFun_finsetSum_of_notMem hf (Finset.notMem_erase _ _)
  have e := h.measure_inter_preimage_eq_mul (Iic (d-δ)) (Iic (δ/2))
    measurableSet_Iic measurableSet_Iic
  refine le_trans (mul_le_mul_of_nonneg_right
    (measureReal_mono (s₂ := g ⁻¹' Iic (d-δ)) ?_) measureReal_nonneg) ?_
  · intro x hx
    change g x ≤ d-δ
    linarith [hx.1,hx.2,hg x]
  · rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← e, ← measureReal_def]
    refine measureReal_mono ?_
    intro x hx
    change g x ≤ d-δ ∧ f i x ≤ δ/2 at hx
    change (∑ j, f j x) ≤ d - δ/2
    linarith [hx.1,hx.2,hg x]

end OWMR.Retail
