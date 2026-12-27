module

public import Solution.Convolution

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

def waitGap (R : Retail) (L : ℕ+) (y : ℝ) :=
  R.receipt L (R.threshold L) (min (R.edge L) y) - R.receipt L (R.threshold L) (R.edge L)

variable {R : Retail} {L : ℕ+} {x y B : ℝ}

theorem Interior.strict_decrease (H : R.Interior L) :
    StrictAntiOn (R.receipt L (R.threshold L)) (Iic (R.edge L)) := by
  obtain ⟨a,_,he,_,_,_,ha⟩ := R.root_receipt H.rate L.pos
  rw [ha.mpr H.root] at he
  intro x _ y hy hxy
  rcases (show y ≤ R.edge L from hy).eq_or_lt with rfl|hlt
  · exact (H.best _).1.lt_of_ne fun h => hxy.ne ((H.best _).2 h.symm)
  have hn := (R.deriv_receipt_mono H.rate L hlt.le).trans_eq ((he _).mpr rfl)
  have hneg := hn.lt_of_ne (mt (he _).mp hlt.ne)
  exact (lt_add_of_pos_right _ (mul_pos_of_neg_of_neg hneg (sub_neg.mpr hxy))).trans_le
    (support_line (R.convex_receipt H.rate L) (R.diff_receipt H.rate L y).hasDerivAt x)

theorem Interior.gap_anti (H : R.Interior L) : Antitone (R.waitGap L) :=
  fun _ _ h => sub_le_sub_right (H.strict_decrease.antitoneOn
    (min_le_left _ _) (min_le_left _ _) (min_le_min le_rfl h)) _

theorem Interior.gap_nonneg (H : R.Interior L) (x : ℝ) : 0 ≤ R.waitGap L x :=
  sub_nonneg.mpr (H.best _).1

theorem Interior.gap_cont (H : R.Interior L) : Continuous (R.waitGap L) :=
  ((R.diff_receipt H.rate L).continuous.comp (continuous_const.min continuous_id)).sub
    continuous_const

theorem waitGap_zero (h : R.edge L ≤ x) : R.waitGap L x = 0 := by
  rw [waitGap,min_eq_left h,sub_self]

theorem Interior.gap_exp (H : R.Interior L) (hx : |x| ≤ B) (hy : 0 ≤ y) :
    R.waitGap L (x+y) ≤ (R.waitGap L (-B) * Real.exp B) * Real.exp (-y) := by
  have hn := H.gap_nonneg (-B)
  rw [mul_assoc,← Real.exp_add]
  rcases le_total (R.edge L) (x+y) with h|h
  · rw [waitGap_zero h]
    exact mul_nonneg hn (Real.exp_pos _).le
  have hb := (abs_le.mp hx).1
  exact (H.gap_anti (hb.trans (le_add_of_nonneg_right hy))).trans
    (le_mul_of_one_le_right hn (Real.one_le_exp_iff.mpr (by linarith [R.edge_neg L.pos])))

theorem Interior.delay_bounds (H : R.Interior L) (hx : |x| ≤ B) (j : ℕ) :
    R.delayCost L x j ∈ Icc 0 (R.waitGap L (-B) * Real.exp B * R.dailyDecay ^ j) := by
  change R.convolve (R.waitGap L) j x ∈ _
  refine ⟨integral_nonneg fun _ => H.gap_nonneg _,?_⟩
  rw [← R.dailyDecay_pow,← integral_const_mul]
  exact integral_mono_ae (R.words_integrable (H.gap_cont.comp (by fun_prop)))
    (R.words_integrable (by fun_prop))
    ((R.words_ae j).mono fun _ hw => H.gap_exp hx (R.X_mem j hw).1)

theorem Interior.delay_cont (H : R.Interior L) (j : ℕ) :
    Continuous (fun x => R.delayCost L x j) := R.cont_convolve H.gap_cont j

theorem Interior.delay_succ (H : R.Interior L) (x : ℝ) (j : ℕ) :
    R.delayCost L x (j+1) = ∫ D, R.delayCost L (x + ∑ i, D i) j ∂R.day :=
  R.convolve_succ H.gap_cont j x

end OWMR.Retail
