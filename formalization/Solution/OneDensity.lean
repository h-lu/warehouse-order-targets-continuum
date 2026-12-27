module

public import Solution.Lead

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {a K : ℝ} {μ : Measure ℝ} {p : ℝ → ℝ}

structure BoxDensity (μ : Measure ℝ) (a K : ℝ) (p : ℝ → ℝ) : Prop where
  bound : 0 < K
  meas : Measurable p
  density : μ = volume.withDensity (fun x => ENNReal.ofReal (p x))
  bounded : ∀ x, p x ∈ Icc 0 K
  pos : ∀ x ∈ Icc 0 a, 0 < p x
  cont : ContinuousOn p (Icc 0 a)
  zero : ∀ x ∉ Icc 0 a, p x = 0

theorem ClosedDensities.box_pdf (H : R.ClosedDensities) (i : Fin R.n) :
    ∃ K p, BoxDensity (R.demand i) (R.A i) K p := by
  obtain ⟨f,hd,hc,hp⟩ := H i
  have h₀ := left_mem_Icc.mpr (R.positive i).1.le
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,h₀⟩ hc
  let p := (Icc 0 (R.A i)).indicator f
  have hu : ∀ᵐ x ∂(R.demand i : Measure ℝ), x ∈ Icc 0 (R.A i) := by
    rw [← R.full i]; exact Measure.support_mem_ae
  have he : EqOn p f (Icc 0 (R.A i)) := fun _ hx => indicator_of_mem hx _
  refine ⟨f y,p,hp y hy,hd.1,(Measure.restrict_eq_self_of_ae_mem hu).symm.trans
    (density_indicator hd measurableSet_Icc),fun x => ?_,
    fun x hx => (hp x hx).trans_eq (he hx).symm,hc.congr he,fun _ hx => indicator_of_notMem hx _⟩
  by_cases hx : x ∈ Icc 0 (R.A i)
  · rw [he hx]; exact ⟨(hp _ hx).le,hm hx⟩
  · rw [show p x = 0 from indicator_of_notMem hx _]; exact left_mem_Icc.mpr (hp _ hy).le

namespace BoxDensity
variable (B : BoxDensity μ a K p)
include B

theorem nn (x : ℝ) : 0 ≤ p x := (B.bounded x).1
theorem norm (x : ℝ) : ‖p x‖ ≤ K := by rw [Real.norm_eq_abs,abs_of_nonneg (B.nn x)]; exact (B.bounded x).2

theorem cont_except {x : ℝ} (hx : x ≠ 0) (ha : x ≠ a) : ContinuousAt p x := by
  by_cases ht : x ∈ Icc 0 a
  · exact B.cont.continuousAt (Icc_mem_nhds (ht.1.lt_of_ne hx.symm) (ht.2.lt_of_ne ha))
  have he : p =ᶠ[𝓝 x] (fun _ => 0) :=
    (isClosed_Icc.isOpen_compl.eventually_mem ht).mono fun _ hu => B.zero _ hu
  exact continuousAt_const.congr he.symm

theorem global : DensityOn μ univ p := by
  simpa only [DensityOn,indicator_univ,Measure.restrict_univ] using
    (show Measurable p ∧ (∀ x ∈ (univ : Set ℝ), 0 ≤ p x) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (p x)) from
        ⟨B.meas,fun x _ => B.nn x,B.density⟩)

end BoxDensity
end OWMR.Retail
