module

public import Solution.Root

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


/-- The erased word retains the product law, independently of the removed entry. -/
theorem erase_measure {n : ℕ} {X : Type} [MeasurableSpace X]
    (μ : Fin (n+1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (j : Fin (n+1)) {s : Set X} {t : Set (Fin n → X)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (Measure.pi μ).real {w | w j ∈ s ∧ (fun k => w (j.succAbove k)) ∈ t} =
      (μ j).real s * (Measure.pi (fun k => μ (j.succAbove k))).real t := by
  have h := (measurePreserving_piFinSuccAbove μ j).measureReal_preimage
    (hs.prod ht).nullMeasurableSet
  rw [measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] at h
  exact h

theorem real_mono_ae {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {s t : Set X} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem real_sum_le {X I : Type} [MeasurableSpace X] [Fintype I] {μ : Measure X}
    [IsFiniteMeasure μ] {s : I → Set X} (hs : ∀ i, MeasurableSet (s i))
    {t : Set X} (ht : MeasurableSet t) {a : ℝ}
    (h : ∀ᵐ x ∂μ, (∑ i, (s i).indicator (1 : X → ℝ) x) ≤ t.indicator (fun _ => a) x) :
    (∑ i, μ.real (s i)) ≤ a * μ.real t := by
  have hi (i) : Integrable ((s i).indicator (1 : X → ℝ)) μ :=
    (integrable_const _).indicator (hs i)
  have he := integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
    ((integrable_const a).indicator ht) h
  rw [integral_finsetSum _ (fun i _ => hi i), integral_indicator_const a ht,
    smul_eq_mul, mul_comm] at he
  refine le_trans (le_of_eq ?_) he
  exact Finset.sum_congr rfl fun i _ => (integral_indicator_one (hs i)).symm

variable (R : Retail)

theorem T_remove {n : ℕ} (w : Fin (n+1) → R.Vec) (j : Fin (n+1)) :
    R.T (n+1) w = R.short (w j) + R.T n (fun k => w (j.succAbove k)) :=
  Fin.sum_univ_succAbove (fun i => R.short (w i)) j

theorem rare_succ_le (n : ℕ) (r : ℝ) : R.rare (n+1) r ≤ R.rare n r := by
  have he := erase_measure (fun _ : Fin (n+1) => R.day) 0 MeasurableSet.univ
    (R.measurable_rare n r)
  rw [probReal_univ, one_mul] at he
  unfold rare words
  rw [← he]
  apply real_mono_ae
  filter_upwards [R.words_ae (n+1)] with w hw
  intro h
  have h0 := R.short_nonneg (hw 0)
  exact ⟨mem_univ _, (le_add_of_nonneg_left h0).trans ((R.T_remove w 0).ge.trans h)⟩

theorem short_band_pos {ε : ℝ} (he : 0 < ε) (hu : 2*ε < R.total) :
    0 < R.day.real {D | R.short D ∈ Icc ε (2*ε)} := by
  have hm : R.total - (3/2)*ε ∈ (R.day.map (fun D => ∑ i, D i)).support := by
    rw [R.sum_day_support]
    constructor <;> linarith
  have h := (Measure.mem_support_iff_forall _).mp hm
    (Ioo (R.total - 2*ε) (R.total - ε)) (Ioo_mem_nhds (by linarith) (by linarith))
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioo] at h
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt (h.trans_le (measure_mono ?_))
  intro D hD
  change R.total - 2*ε < ∑ i, D i ∧ ∑ i, D i < R.total - ε at hD
  change R.total - ∑ i, D i ∈ Icc _ _
  constructor <;> linarith [hD.1,hD.2]

end OWMR.Retail
