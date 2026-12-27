module

public import Solution.Support

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem index_exists : Nonempty (Fin R.n) :=
  ⟨⟨0, by have := R.two; omega⟩⟩

theorem min_index (a : R.Vec) :
    ∃ i, sInf (range a) = a i ∧ ∀ j, a i ≤ a j := by
  let _ := R.index_exists
  obtain ⟨i, -, h⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨i, IsLeast.csInf_eq ⟨mem_range_self _, ?_⟩, fun j => h j (Finset.mem_univ _)⟩
  rintro _ ⟨j, rfl⟩
  exact h j (Finset.mem_univ _)

theorem d_pos : 0 < R.d := by
  obtain ⟨i,e,-⟩ := R.min_index R.A
  exact lt_of_lt_of_eq (R.positive i).1 e.symm

theorem Hmin_pos : 0 < R.Hmin := by
  obtain ⟨i,e,-⟩ := R.min_index R.H
  exact lt_of_lt_of_eq (R.positive i).2.1 e.symm

theorem Pmin_pos : 0 < R.Pmin := by
  obtain ⟨i,e,-⟩ := R.min_index R.P
  exact lt_of_lt_of_eq (R.positive i).2.2 e.symm

theorem d_le (i : Fin R.n) : R.d ≤ R.A i :=
  csInf_le (finite_range _).bddBelow (mem_range_self i)

theorem Hmin_le (i : Fin R.n) : R.Hmin ≤ R.H i :=
  csInf_le (finite_range _).bddBelow (mem_range_self i)

theorem Pmin_le (i : Fin R.n) : R.Pmin ≤ R.P i :=
  csInf_le (finite_range _).bddBelow (mem_range_self i)

theorem d_lt_total : R.d < R.total := by
  calc
    R.d < (R.n : ℝ) * R.d := lt_mul_of_one_lt_left R.d_pos (by exact_mod_cast R.two)
    _ = ∑ _ : Fin R.n, R.d := by simp
    _ ≤ R.total := Finset.sum_le_sum fun i _ => R.d_le i

theorem total_pos : 0 < R.total := R.d_pos.trans R.d_lt_total

theorem endpoint_pos (i : Fin R.n) : 0 < R.endpoint i := by
  unfold endpoint
  have := (R.positive i).1
  positivity

theorem A_nonneg : 0 ≤ R.A := fun i => (R.positive i).1.le

instance demand_null (i : Fin R.n) : NullSingletonClass (R.demand i : Measure ℝ) :=
  nullSingleton_of_noAtoms (R.atomless i)

instance words_prob (j : ℕ) : IsProbabilityMeasure (R.words j) := by
  unfold words
  infer_instance

instance stream_prob : IsProbabilityMeasure R.stream := by
  unfold stream
  infer_instance

instance experiment_prob (z : Seed) : IsProbabilityMeasure (R.experiment z) := by
  unfold experiment
  infer_instance

theorem day_support : R.day.support = R.box := by
  unfold day box
  rw [support_pi]
  ext x
  simp only [mem_ofPred, R.full, mem_Icc]
  exact forall_and

theorem day_ae : ∀ᵐ D ∂R.day, D ∈ R.box := by
  rw [← R.day_support]
  exact Measure.support_mem_ae

theorem words_support (j : ℕ) : (R.words j).support = R.wordBox j := by
  simp only [words, support_pi, R.day_support, wordBox]

theorem words_ae (j : ℕ) : ∀ᵐ w ∂R.words j, ∀ t, w t ∈ R.box := by
  change ∀ᵐ w ∂R.words j, w ∈ R.wordBox j
  rw [← R.words_support]
  exact Measure.support_mem_ae

theorem wordBox_eq (j : ℕ) : R.wordBox j = Icc 0 (fun _ => R.A) := by
  ext w
  exact forall_and

theorem wordBox_compact (j : ℕ) : IsCompact (R.wordBox j) := by
  rw [R.wordBox_eq]
  exact isCompact_Icc

theorem wordBox_connected (j : ℕ) : IsPreconnected (R.wordBox j) := by
  rw [R.wordBox_eq]
  exact (convex_Icc _ _ (𝕜 := ℝ)).isPreconnected

@[fun_prop] theorem cont_X (j : ℕ) : Continuous (R.X j) := by
  unfold X
  fun_prop

theorem X_mono (j : ℕ) : Monotone (R.X j) := by
  intro x y h
  exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => h t i

theorem X_support (j : ℕ) : ((R.words j).map (R.X j)).support =
    Icc 0 ((j : ℝ) * R.total) := by
  have hs := support_increasing ((R.words_support j).trans (R.wordBox_eq j))
    (fun _ => R.A_nonneg) (R.wordBox_eq j ▸ R.wordBox_connected j)
    (R.cont_X j) (R.X_mono j)
  simpa [X, total] using hs

theorem sum_day_support : (R.day.map (fun x => ∑ i, x i)).support = Icc 0 R.total := by
  have hs := support_increasing R.day_support R.A_nonneg
    (convex_Icc (𝕜 := ℝ) _ _).isPreconnected
    (show Continuous (fun x : R.Vec => ∑ i, x i) by fun_prop)
    (fun _ _ h => Finset.sum_le_sum fun i _ => h i)
  simpa [total] using hs

theorem day_sum_null (y : ℝ) : R.day {x | ∑ i, x i = y} = 0 := by
  have go : ∀ n : ℕ, 0 < n → ∀ μ : Fin n → ProbabilityMeasure ℝ,
      (∀ i, NullSingletonClass (μ i : Measure ℝ)) →
      Measure.pi (fun i => (μ i : Measure ℝ)) {x | ∑ i, x i = y} = 0 := by
    rintro (_|n) hn μ hμ
    · exact (lt_irrefl 0 hn).elim
    exact sum_null _ (fun _ x => x) (fun _ => measurable_id)
      (fun z => (hμ 0).measure_singleton z) y
  exact go R.n (by have := R.two; omega) R.demand R.demand_null

theorem X_noAtoms (j : ℕ) (hj : 0 < j) : NoAtoms ((R.words j).map (R.X j)) := by
  have : NullSingletonClass ((R.words j).map (R.X j)) := by
    constructor
    intro y
    rw [Measure.map_apply (R.cont_X j).measurable (measurableSet_singleton _)]
    cases j with
    | zero => exact (lt_irrefl 0 hj).elim
    | succ j =>
      exact sum_null (fun _ : Fin (j+1) => R.day) (fun _ x => ∑ i, x i)
        (by intro; fun_prop) R.day_sum_null y
  exact noAtoms_of_nullSingleton _

instance retailLaw_prob (i : Fin R.n) : IsProbabilityMeasure (R.retailLaw i) := by
  unfold retailLaw
  infer_instance

instance retailLaw_null (i : Fin R.n) : NullSingletonClass (R.retailLaw i) := by
  constructor
  intro y
  unfold retailLaw
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  apply sum_null (fun _ : Fin ((R.lead i : ℕ)+1) => R.day) (fun _ x => x i)
    (fun _ => measurable_pi_apply i) _ y
  intro x
  exact Measure.pi_eval_preimage_null (fun k => (R.demand k : Measure ℝ)) (i := i)
    (measure_singleton x)

theorem retail_support (i : Fin R.n) :
    (R.retailLaw i).support = Icc 0 (R.endpoint i) := by
  let j := (R.lead i : ℕ) + 1
  have hs := support_increasing ((R.words_support j).trans (R.wordBox_eq j))
    (fun _ => R.A_nonneg) (R.wordBox_eq j ▸ R.wordBox_connected j)
    (show Continuous (fun w : Fin j → R.Vec => ∑ t, w t i) by fun_prop)
    (fun _ _ h => Finset.sum_le_sum fun t _ => h t i)
  simpa [j, retailLaw, endpoint] using hs

theorem retail_ae (i : Fin R.n) :
    ∀ᵐ y ∂R.retailLaw i, y ∈ Icc 0 (R.endpoint i) := by
  rw [← R.retail_support i]
  exact Measure.support_mem_ae

theorem F_mono (i : Fin R.n) : Monotone (R.F i) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem F_strict (i : Fin R.n) : StrictMonoOn (R.F i) (Icc 0 (R.endpoint i)) := by
  intro x hx y hy h
  obtain ⟨z, hxz, hzy⟩ := exists_between h
  have hz : z ∈ (R.retailLaw i).support :=
    (R.retail_support i).symm ▸ (show z ∈ Icc 0 (R.endpoint i) from
      ⟨hx.1.trans hxz.le, hzy.le.trans hy.2⟩)
  have hp := (Measure.mem_support_iff_forall _).mp hz (Iic y \ Iic x)
    (mem_of_superset (Ioo_mem_nhds hxz hzy) fun _ hu => ⟨hu.2.le, not_le.mpr hu.1⟩)
  apply sub_pos.mp
  unfold F
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr h.le) measurableSet_Iic]
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

theorem F_zero (i : Fin R.n) : R.F i 0 = 0 := by
  apply (measureReal_eq_zero_iff (μ := R.retailLaw i) (s := Iic 0)).mpr
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [R.retail_ae i, ae_avoid 0] with x hx h0
  exact not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm h0))

theorem F_end (i : Fin R.n) : R.F i (R.endpoint i) = 1 := by
  have he : Iic (R.endpoint i) =ᵐ[R.retailLaw i] univ := by
    filter_upwards [R.retail_ae i] with x hx
    exact ⟨fun _ => trivial, fun _ => hx.2⟩
  rw [F, measureReal_congr he, measureReal_def, measure_univ, ENNReal.toReal_one]

@[fun_prop] theorem cont_F (i : Fin R.n) : Continuous (R.F i) := by
  have he : R.F i = fun x => ∫ y, (Iic x).indicator (1 : ℝ → ℝ) y ∂R.retailLaw i :=
    funext fun _ => (integral_indicator_one measurableSet_Iic).symm
  rw [he, continuous_iff_continuousAt]
  intro x
  refine continuousAt_of_dominated (bound := fun _ => 1)
    (Eventually.of_forall fun t => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun y => ?_) (integrable_const _) ?_
  · by_cases h : y ∈ Iic t <;> simp [h]
  filter_upwards [ae_avoid x] with y hy
  rcases lt_or_gt_of_ne hy with h|h
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [lt_mem_nhds h] with z hz
    simp [show y ≤ z from le_of_lt hz]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h] with z hz
    simp [not_le.mpr (show z < y from hz)]

theorem distribution : R.distributionGoal :=
  ⟨R.d_pos, R.d_lt_total, R.Pmin_pos, R.Hmin_pos, R.day_support,
   fun j => ⟨inferInstance, R.words_support j, fun hj => ⟨R.X_noAtoms j hj, R.X_support j⟩⟩,
   fun i => ⟨inferInstance, noAtoms_of_nullSingleton _, R.retail_support i, R.cont_F i,
     R.F_strict i, R.F_zero i, R.F_end i⟩⟩

end OWMR.Retail
