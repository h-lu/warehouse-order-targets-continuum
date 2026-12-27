module

public import Solution.OptimalRun

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem average_squeeze {c : ℝ≥0∞} {N : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hl : ∀ t : ℕ, t * c ≤ N t + B) (hu : ∀ t : ℕ, N t ≤ t * c + B) :
    Tendsto (fun t : ℕ => N t / (t:ℝ≥0∞)) atTop (𝓝 c) := by
  have ht := constant_total c
  have h₁ := (shift_averages (M := fun t => t * c) (N := N) (k := 0)
    hB (Eventually.of_forall hl)).2
  have h₂ := (shift_averages (M := N) (N := fun t => t * c) (k := 0)
    hB (Eventually.of_forall hu)).1
  exact tendsto_of_le_liminf_of_limsup_le (ht.liminf_eq.ge.trans h₁) (h₂.trans ht.limsup_eq.le)

variable {R : Retail} {L : ℕ+} {X : Type} [MeasurableSpace X] {ν : Measure X}
  {h c B P : ℝ} {V : R.State L → ℝ} {x : X → ℕ → R.Pair L} {D : X → ℕ → R.Vec}
  {S K M : ℝ → ℝ}

namespace OptimalRun
variable (H : R.OptimalRun ν h c V x D)
include H

theorem sum (T : ℕ) :
    R.bundle ν h x T = ∑ j ∈ Finset.range T,
      ∫⁻ ω, ENNReal.ofReal (R.cost h (x ω j).1 (x ω j).2) ∂ν :=
  lintegral_finsetSum _ (fun j _ =>
    ((R.cont_cost h).measurable.comp (H.fresh j).measurable.fst).ennreal_ofReal)

variable [IsProbabilityMeasure ν]

theorem telescope (hh : h ∈ R.rates) (hc : 0 ≤ c) (hv : R.TestValue V) (T : ℕ) :
    R.bundle ν h x T + (∫⁻ ω, ENNReal.ofReal (V (x ω T).1) ∂ν) =
      (T:ℝ≥0∞) * ENNReal.ofReal c + (∫⁻ ω, ENNReal.ofReal (V (x ω 0).1) ∂ν) := by
  induction T with
  | zero => simp [H.sum]
  | succ T ih =>
    rw [H.sum,Finset.sum_range_succ,← H.sum,add_assoc,H.one hh hc hv,
      add_comm (ENNReal.ofReal c),← add_assoc,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    ac_rfl

theorem exact_cost (hh : h ∈ R.rates) (he : R.Equation h c V P M S K)
    (hB : ∀ᵐ ω ∂ν, ‖(x ω 0).1‖ ≤ B) (T : ℕ) :
    R.bundle ν h x T =
      ENNReal.ofReal ((T:ℝ)*c + (∫ ω, V (x ω 0).1 ∂ν) - (∫ ω, V (x ω T).1 ∂ν)) := by
  have ht := H.integrable he hB
  have hV (t : ℕ) := ofReal_integral_eq_lintegral_ofReal (ht t).1
    (H.path.mono fun _ hw => he.test.nonneg _ (hw t).2.1)
  have h := H.telescope hh he.2.1 he.test T
  rw [← hV T,← hV 0] at h
  rw [ENNReal.ofReal_sub _ (ht T).2.1,ENNReal.ofReal_add
    (mul_nonneg (Nat.cast_nonneg _) he.2.1) (ht 0).2.1,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,← h,ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem average (hh : h ∈ R.rates) (he : R.Equation h c V P M S K)
    (hB : ∀ᵐ ω ∂ν, ‖(x ω 0).1‖ ≤ B) :
    Tendsto (fun T : ℕ => R.bundle ν h x T / (T:ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal c)) := by
  have hv (t : ℕ) : (∫⁻ ω, ENNReal.ofReal (V (x ω t).1) ∂ν) ≤
      ENNReal.ofReal (S (R.pathBound L P M B)) := by
    obtain ⟨ht,_,hu⟩ := H.integrable he hB t
    rw [← ofReal_integral_eq_lintegral_ofReal ht (H.path.mono fun _ hw =>
      he.test.nonneg _ (hw t).2.1)]
    exact ENNReal.ofReal_le_ofReal hu
  refine average_squeeze (B := ENNReal.ofReal (S (R.pathBound L P M B))) ENNReal.ofReal_ne_top
    (fun T => ?_) (fun T => ?_)
  · exact (le_add_right le_rfl).trans ((H.telescope hh he.2.1 he.test T).ge.trans
      (add_le_add_right (hv T) _))
  · exact (le_add_right le_rfl).trans ((H.telescope hh he.2.1 he.test T).le.trans
      (add_le_add_right (hv 0) _))

end OptimalRun
end OWMR.Retail
