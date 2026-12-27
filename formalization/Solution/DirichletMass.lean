module

public import Solution.DirichletStep

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

namespace Dirichlet

theorem fin_integral {n : ℕ} (c p : Fin n → ℝ) {b : ℝ} (hc : ∀ i, 0 < c i)
    (hp : ∀ i, 0 < p i) (hb : 0 < b) (r : ℝ) (hr : 0 < r) :
    (∫⁻ z, kernel c p b r z) = ENNReal.ofReal
      (r ^ ((∑ i, p i) + b - 1) * factor c p b) := by
  induction n generalizing r with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => ℝ) 0, lintegral_dirac]
    have h0 : (0 : Fin 0 → ℝ) ∈ region r := by simp [region,hr]
    rw [kernel, indicator_of_mem h0]
    simp [factor, (Real.Gamma_pos_of_pos hb).ne']
  | succ n ih =>
    exact recurse c p b hc hp hb r hr
      (fun _ hs => ih _ _ (fun i => hc i.succ) (fun i => hp i.succ) _ hs)

variable {I : Type} [Fintype I]

theorem kernel_integral (c p : I → ℝ) {b : ℝ} (hc : ∀ i, 0 < c i)
    (hp : ∀ i, 0 < p i) (hb : 0 < b) (r : ℝ) (hr : 0 < r) :
    (∫⁻ z, kernel c p b r z) = ENNReal.ofReal
      (r ^ ((∑ i, p i) + b - 1) * factor c p b) := by
  let e := Fintype.equivFin I
  have he : MeasurePreserving (fun x : I → ℝ => x ∘ e.symm) volume volume :=
    volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have h := he.lintegral_comp (measurable_kernel (c ∘ e.symm) (p ∘ e.symm) b r)
  rw [fin_integral (c ∘ e.symm) (p ∘ e.symm) (fun i => hc (e.symm i)) (fun i => hp (e.symm i)) hb _ hr] at h
  have hprod : (∏ i, (c ∘ e.symm) i * Real.Gamma ((p ∘ e.symm) i)) =
      ∏ i, c i * Real.Gamma (p i) := e.symm.prod_comp fun i => c i * Real.Gamma (p i)
  rw [factor, hprod] at h
  simp only [Function.comp_apply, e.symm.sum_comp] at h
  refine Eq.trans (lintegral_congr fun x => ?_) h
  have hmem : x ∘ e.symm ∈ region r ↔ x ∈ region r := by
    simp only [region, mem_ofPred_eq, Function.comp_apply, e.symm.sum_comp]
    exact and_congr_left' (e.symm.forall_congr_right (q := fun i => 0 < x i))
  by_cases hx : x ∈ region r
  · rw [kernel, kernel, indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
    simp only [Function.comp_apply, e.symm.sum_comp,
      e.symm.prod_comp (fun i => c i * x i ^ (p i-1))]
  · rw [kernel, kernel, indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]

end Dirichlet
end OWMR.Retail
