module

public import Solution.ShortWords

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem measurable_smallBox (L : ℕ) (δ : ℝ) : MeasurableSet (R.smallBox L δ) := by
  unfold smallBox
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    (show Measurable (fun x : Fin L → R.Vec => x j i) by fun_prop) measurableSet_Ioc

theorem measurable_simplex (L : ℕ) : MeasurableSet (R.simplex L) :=
  measurableSet_Ici.inter (measurableSet_le (R.cont_X L).measurable measurable_const)

theorem outside_entry {δ : ℝ} (hδ : 0 < δ) (L : ℕ) (j : Fin L) (i : Fin R.n) :
    (R.shortWords L).real {x | R.X L x ≤ R.d ∧ δ < x j i} ≤
      R.rare L (R.d-δ/2) / (R.shortfall i).real (Iic (δ/2)) := by
  rw [le_div_iff₀ (R.small_shortfall (half_pos hδ) i), R.rare_X,
    ← (R.shortWords_eval L j i).measureReal_preimage measurableSet_Iic.nullMeasurableSet]
  have h := reinsert_bound (fun a : Fin L × Fin R.n => fun x : Fin L → R.Vec => x a.1 a.2)
    (fun a => (R.shortWords_eval L a.1 a.2).measurable) (R.shortWords_independent L)
    (j,i) R.d δ
  simpa only [Fintype.sum_prod_type, X] using h

theorem outside_bound {δ : ℝ} (hδ : 0 < δ) (L : ℕ) :
    R.outside δ L ∈ Icc 0
      (R.d * (L : ℝ) * ∑ i, R.rare L (R.d-δ/2) / (R.shortfall i).real (Iic (δ/2))) := by
  refine ⟨integral_nonneg fun _ => le_max_right _ _, ?_⟩
  let s := fun a : Fin L × Fin R.n => {x : Fin L → R.Vec | R.X L x ≤ R.d ∧ δ < x a.1 a.2}
  have hs (a) : MeasurableSet (s a) :=
    (measurableSet_le (R.cont_X L).measurable measurable_const).inter
      (measurableSet_lt measurable_const (R.shortWords_eval L a.1 a.2).measurable)
  have hb := (R.measurable_smallBox L δ).compl
  rw [outside, ← integral_indicator hb, mul_assoc]
  refine le_trans (integral_le_constant_on ((R.integrable_slack L).indicator hb)
    (a := R.d) (MeasurableSet.iUnion hs) ?_) ?_
  · filter_upwards [R.shortWords_pos L] with x hx
    by_cases ha : x ∈ R.smallBox L δ
    · rw [indicator_of_notMem (notMem_compl_iff.mpr ha)]
      exact ⟨R.d_pos.le,fun _ => le_rfl⟩
    rw [indicator_of_mem (mem_compl ha)]
    have hx0 : 0 ≤ R.X L x :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hx j i).le
    refine ⟨max_le (sub_le_self _ hx0) R.d_pos.le, fun hn => ?_⟩
    refine max_le (sub_nonpos.mpr (le_of_not_ge fun h => ha ?_)) le_rfl
    intro j i
    exact ⟨hx j i, le_of_not_gt fun hi => hn (mem_iUnion.mpr ⟨(j,i),h,hi⟩)⟩
  · apply mul_le_mul_of_nonneg_left _ R.d_pos.le
    refine (measureReal_iUnion_fintype_le s).trans ?_
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      R.outside_entry hδ L j i).trans (le_of_eq (by simp))

theorem outside_little {δ : ℝ} (hδ : δ ∈ Ioo 0 R.d) :
    Asymptotics.IsLittleO atTop (R.outside δ) R.EZ := by
  have hp := half_pos hδ.1
  let p := fun i => (R.shortfall i).real (Iic (δ/2))
  have hp' : ∀ i, 0 < p i := R.small_shortfall hp
  have h0 : 0 ≤ R.d * ∑ i, (p i)⁻¹ :=
    mul_nonneg R.d_pos.le (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp' i).le)
  apply R.little_EZ (δ := δ/2) ⟨hp, by linarith [hδ.2]⟩ 1 h0
  refine Eventually.of_forall fun L => ?_
  have hb := R.outside_bound hδ.1 L
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  refine hb.2.trans (le_of_eq ?_)
  simp only [div_eq_mul_inv, ← Finset.mul_sum, p, pow_one]
  ring

theorem discarded_proof : R.discardedGoal :=
  ⟨fun L => ⟨R.shortWords_pi L,R.EZ_slack L⟩, fun _ hδ =>
    ⟨R.small_shortfall (half_pos hδ.1), R.outside_bound hδ.1, R.outside_little hδ⟩⟩

end OWMR.Retail
