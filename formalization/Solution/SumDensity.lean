module

public import Solution.OneDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {μ : Measure ℝ} {a K : ℝ} {p : ℝ → ℝ}

def sumPDF (ν : Measure ℝ) (p : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, p (x-y) ∂ν

namespace BoxDensity
variable (B : BoxDensity μ a K p) (ν : Measure ℝ) [IsProbabilityMeasure ν]
include B

theorem integrable_shift (x : ℝ) : Integrable (fun y => p (x-y)) ν :=
  Integrable.of_bound (B.meas.comp (by fun_prop)).aestronglyMeasurable K
    (Eventually.of_forall fun _ => B.norm _)

theorem bounds (x : ℝ) : sumPDF ν p x ∈ Icc 0 K :=
  ⟨integral_nonneg fun _ => B.nn _,by
    simpa [sumPDF] using integral_mono (B.integrable_shift ν x) (integrable_const K)
      (show (fun y => p (x-y)) ≤ fun _ => K from fun _ => (B.bounded _).2)⟩

theorem sum_cont [NullSingletonClass ν] : Continuous (sumPDF ν p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine continuousAt_of_dominated (F := fun x y => p (x-y)) (bound := fun _ => K)
    (Eventually.of_forall fun t => (B.integrable_shift ν t).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => B.norm _) (integrable_const K) ?_
  filter_upwards [ae_avoid (μ := ν) x,ae_avoid (μ := ν) (x-a)] with y hy hy'
  exact (B.cont_except (sub_ne_zero.mpr hy.symm) (show x-y ≠ a by intro h; exact hy' (by linarith))).comp
    (f := fun t => t-y) (x := x) (by fun_prop)

theorem sum_pos {b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : ν.support = Icc 0 b)
    {x : ℝ} (hx : x ∈ Ioo 0 (a+b)) : 0 < sumPDF ν p x := by
  obtain ⟨y,hy,hz⟩ := exists_between (max_lt (lt_min hx.1 hb)
    (lt_min (sub_lt_self x ha) (by linarith [hx.2])))
  have hm : y ∈ ν.support := by
    rw [hs]; exact ⟨(max_lt_iff.mp hy).1.le,(lt_min_iff.mp hz).2.le⟩
  have hp := (Measure.mem_support_iff_forall y).mp hm _ (Ioo_mem_nhds
    (max_lt_iff.mp hy).2 (lt_min_iff.mp hz).1)
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => B.nn _)
    (B.integrable_shift ν x)).mpr
  exact hp.trans_le (measure_mono fun z h => (B.pos (x-z)
    ⟨sub_nonneg.mpr h.2.le,by linarith [h.1]⟩).ne')

theorem sum_density [SFinite μ] :
    (ν.prod μ).map (fun q => q.1 + q.2) =
      volume.withDensity (fun x => ENNReal.ofReal (sumPDF ν p x)) := by
  ext S hS
  have hs := hS.preimage (show Measurable (fun q : ℝ × ℝ => q.1+q.2) by fun_prop)
  rw [Measure.map_apply (by fun_prop) hS,Measure.prod_apply hs,withDensity_apply _ hS]
  have he (x) : ENNReal.ofReal (sumPDF ν p x) = ∫⁻ y, ENNReal.ofReal (p (x-y)) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (B.integrable_shift ν x) (Eventually.of_forall fun _ => B.nn _)
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (p (x-y)))
    ((B.meas.comp (show Measurable (fun q : ℝ × ℝ => q.1-q.2) by fun_prop)).ennreal_ofReal.aemeasurable)]
  apply lintegral_congr
  intro y
  have hy := hs.preimage (show Measurable (Prod.mk y : ℝ → ℝ × ℝ) by fun_prop)
  rw [B.density,withDensity_apply _ hy,
    ← lintegral_indicator hS,← lintegral_add_left_eq_self (S.indicator (fun x => ENNReal.ofReal (p (x-y)))) y,
    ← lintegral_indicator hy]
  apply lintegral_congr
  intro z
  change ((fun t => y + t) ⁻¹' S).indicator _ z = _
  by_cases h : y+z ∈ S
  · rw [indicator_of_mem (show z ∈ (fun t => y + t) ⁻¹' S from h),indicator_of_mem h,add_sub_cancel_left]
  · rw [indicator_of_notMem (show z ∉ (fun t => y + t) ⁻¹' S from h),indicator_of_notMem h]

end BoxDensity
end OWMR.Retail
