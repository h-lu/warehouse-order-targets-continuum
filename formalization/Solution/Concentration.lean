module

public import Solution.Band

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem rare_mono (L : ℕ) : Monotone (R.rare L) :=
  fun _ _ h => measureReal_mono fun _ hw => le_trans hw h

/-- The constant is chosen before the word length. Each induction step
uses a new interior level, preserving a positive gap for the next step. -/
theorem iterate_band (k : ℕ) {r s : ℝ} (hr : 0 < r) (hs : r < s) (hu : s ≤ R.d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L →
      (L : ℝ)^k * R.rare L r ≤ C * R.rare L s := by
  induction k generalizing s with
  | zero =>
    exact ⟨1, zero_lt_one, fun L _ => by simpa using R.rare_mono L hs.le⟩
  | succ k ih =>
    let ε := (s-r)/4
    have he : 0 < ε := by unfold ε; linarith
    have hm : r < s-2*ε := by unfold ε; linarith
    obtain ⟨C, hC, h⟩ := ih hm (by linarith)
    let p := R.day.real {D | R.short D ∈ Icc ε (2*ε)}
    obtain ⟨hp, hb⟩ := R.band_bound ε s he (by linarith) hu
    change 0 < p at hp
    have hs0 := hr.trans hs
    refine ⟨(C * (s/ε))/p, by positivity, fun L hL => ?_⟩
    have hl : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
    have ha := mul_le_mul_of_nonneg_left (h L hL) (mul_nonneg hl hp.le)
    have hz := mul_le_mul_of_nonneg_left ((hb L hL).1.trans (hb L hL).2) hC.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, pow_succ]
    change C * (L * p * _) ≤ _ at hz
    convert (ha.trans (le_trans (le_of_eq (by ring)) hz)) using 1 <;> ring

theorem rare_EZ_bound {δ : ℝ} (hδ : δ ∈ Ioo 0 R.d) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L →
      R.rare L (R.d-δ) / R.EZ L ≤ C / (L : ℝ)^k := by
  have hd : 0 < δ/2 := half_pos hδ.1
  obtain ⟨C,hC,h⟩ := R.iterate_band k (sub_pos.mpr hδ.2)
    (show R.d-δ < R.d-δ/2 by linarith) (by linarith)
  refine ⟨C/(δ/2), by positivity, fun L hL => ?_⟩
  rw [div_le_div_iff₀ (R.EZ_pos L) (by positivity), mul_comm _ (_ ^ k),
    div_mul_eq_mul_div, le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_right (h L hL) hd.le).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (R.EZ_lower (δ/2) L) hC.le))

theorem concentration_proof : R.concentrationGoal := by
  refine ⟨R.band_bound, fun δ hδ => ⟨R.EZ_lower _, fun k _ => ?_⟩⟩
  obtain ⟨C,hC,h⟩ := R.rare_EZ_bound hδ k
  exact ⟨C,hC,(eventually_gt_atTop 0).mono h⟩

end OWMR.Retail
