module

public import Solution.Remove

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem count_band (n : ℕ) (ε r : ℝ) (he : 0 < ε) :
    ((n+1 : ℕ) : ℝ) * R.day.real {D | R.short D ∈ Icc ε (2*ε)} * R.rare n (r-2*ε)
      ≤ (r/ε) * R.rare (n+1) r := by
  let a := {D | R.short D ∈ Icc ε (2*ε)}
  let b := {w | R.T n w ≤ r-2*ε}
  let s := fun j : Fin (n+1) => {w : Fin (n+1) → R.Vec |
    w j ∈ a ∧ (fun k => w (j.succAbove k)) ∈ b}
  have ha : MeasurableSet a := R.cont_short.measurable measurableSet_Icc
  have hb : MeasurableSet b := R.measurable_rare _ _
  have hs (j) : MeasurableSet (s j) := ((show Measurable (fun w : Fin (n+1) → R.Vec => w j) by fun_prop) ha).inter
    ((show Measurable (fun w : Fin (n+1) → R.Vec => fun k => w (j.succAbove k))
      by fun_prop) hb)
  have hp (j) : (R.words (n+1)).real (s j) = R.day.real a * R.rare n (r-2*ε) :=
    erase_measure (fun _ => R.day) j ha hb
  suffices (∑ j, (R.words (n+1)).real (s j)) ≤ r/ε * R.rare (n+1) r by
    simpa [hp, a, mul_assoc] using this
  refine real_sum_le hs (R.measurable_rare _ _) ?_
  filter_upwards [R.words_ae (n+1)] with w hw
  by_cases ht : R.T (n+1) w ≤ r
  · rw [indicator_of_mem (show w ∈ {v | R.T (n+1) v ≤ r} from ht), le_div_iff₀ he,
      Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro j _
    by_cases h : w ∈ s j
    · rw [indicator_of_mem h, Pi.one_apply, one_mul]
      exact h.1.1
    · rw [indicator_of_notMem h, zero_mul]
      exact R.short_nonneg (hw j)
  · rw [indicator_of_notMem (show w ∉ {v | R.T (n+1) v ≤ r} from ht)]
    exact le_of_eq (Finset.sum_eq_zero fun j _ => indicator_of_notMem
      (show w ∉ s j by
        intro h
        apply ht
        rw [R.T_remove w j]
        exact (add_le_add h.1.2 h.2).trans (le_of_eq (add_sub_cancel _ _))) _)

theorem band_bound (ε r : ℝ) (he : 0 < ε) (hr : 2*ε < r) (hu : r ≤ R.d) :
    let p := R.day.real {D | R.short D ∈ Icc ε (2*ε)}
    0 < p ∧ ∀ L : ℕ, 0 < L →
      (L : ℝ)*p*R.rare L (r-2*ε) ≤ (L : ℝ)*p*R.rare (L-1) (r-2*ε) ∧
      (L : ℝ)*p*R.rare (L-1) (r-2*ε) ≤ (r/ε)*R.rare L r := by
  have hp := R.short_band_pos he (hr.trans (hu.trans_lt R.d_lt_total))
  refine ⟨hp, ?_⟩
  rintro (_|n) hL
  · exact (lt_irrefl _ hL).elim
  · exact ⟨mul_le_mul_of_nonneg_left (R.rare_succ_le n _)
      (mul_nonneg (Nat.cast_nonneg _) hp.le), R.count_band n ε r he⟩

theorem EZ_lower (δ : ℝ) (L : ℕ) :
    δ * R.rare L (R.d-δ) ≤ R.EZ L := by
  have hs := R.measurable_rare L (R.d-δ)
  rw [rare, mul_comm, ← smul_eq_mul, ← integral_indicator_const δ hs]
  refine integral_mono ((integrable_const _).indicator hs) (R.integrable_Z L) fun w => ?_
  by_cases h : R.T L w ≤ R.d-δ
  · rw [indicator_of_mem (show w ∈ {w | R.T L w ≤ R.d-δ} from h), R.Z_eq]
    exact (le_sub_comm.mp h).trans (le_max_left _ _)
  · rw [indicator_of_notMem (show w ∉ {w | R.T L w ≤ R.d-δ} from h)]
    exact R.Z_nonneg _ _

end OWMR.Retail
