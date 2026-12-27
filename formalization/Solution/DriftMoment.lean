module

public import Solution.DriftExp

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {m : ℕ} {l a B : ℝ}

open scoped Classical

theorem square_by_exp {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) :
    x^2 ≤ 4/l^2 * Real.exp (l*x) := by
  have h : l*x/2 ≤ Real.exp (l*x/2) := by linarith [Real.add_one_le_exp (l*x/2)]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at hs
  field_simp
  rw [mul_comm l x] at hs
  linarith

namespace Control
variable (C)

theorem walkExp_mean (m : ℕ) (l : ℝ) (k : ℕ) :
    Integrable (C.walkExp m l k) R.stream ∧
    (∫ D, C.walkExp m l (k+1) D ∂R.stream) ≤
      1 + jumpMean C m l * ∫ D, C.walkExp m l k D ∂R.stream := by
  have step (n : ℕ) (hi : Integrable (C.walkExp m l n) R.stream) :
      Integrable (C.walkExp m l (n+1)) R.stream ∧
      (∫ D, C.walkExp m l (n+1) D ∂R.stream) ≤
        1 + jumpMean C m l * ∫ D, C.walkExp m l n D ∂R.stream := by
    have he : ∀ D E, (∀ j < n, D j = E j) → C.walkExp m l n D = C.walkExp m l n E :=
      fun D E h => by rw [walkExp,walkExp,C.drift_agree _ _ _ _ h]
    obtain ⟨hp,hm⟩ := R.independent_product (C.walkExp_meas _ _ _) he hi (jump_int C m l).1
    have ht := (integrable_const (1:ℝ)).add hp
    have hh : Integrable (C.walkExp m l (n+1)) R.stream :=
      ht.mono' (C.walkExp_meas _ _ _).aestronglyMeasurable (Eventually.of_forall fun D =>
        (abs_of_pos (Real.exp_pos _)).le.trans (C.walkExp_step _ _ _ D))
    have hu := integral_mono hh ht (C.walkExp_step _ _ _)
    simp only [Pi.add_apply,integral_add (integrable_const _) hp,hm,integral_const,
      probReal_univ,one_smul] at hu
    rw [jumpMean,mul_comm (∫ d, jumpExp C m l d ∂R.day)]
    exact ⟨hh,hu⟩
  have hi (n) : Integrable (C.walkExp m l n) R.stream := by
    induction n with
    | zero => exact integrable_const (μ := R.stream) (Real.exp (l*1))
    | succ n ih => exact (step n ih).1
  exact ⟨hi _,(step k (hi k)).2⟩

theorem moment (ha : jumpMean C m l ∈ Ioo 0 1) (hl : 0 < l) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, Integrable (fun D => R.drift C m D k ^ 2) R.stream ∧
      (∫ D, R.drift C m D k ^ 2 ∂R.stream) ≤ B := by
  let a := jumpMean C m l
  let M := Real.exp l + 1/(1-a)
  have hp : 0 < 1-a := sub_pos.mpr ha.2
  have hM : 0 < M := by unfold M; positivity
  have ht : 1+a*M ≤ M := by
    have h₁ : 1 ≤ (1-a)*M := by
      rw [show M = Real.exp l + _ from rfl,mul_add,mul_one_div,div_self hp.ne']
      exact le_add_of_nonneg_left (mul_pos hp (Real.exp_pos _)).le
    linarith
  have hE (k) : (∫ D, C.walkExp m l k D ∂R.stream) ≤ M := by
    induction k with
    | zero =>
      simp only [walkExp,drift,mul_one,integral_const,probReal_univ,one_smul]
      exact le_add_of_nonneg_right (by positivity)
    | succ k ih =>
      exact (C.walkExp_mean _ _ k).2.trans ((add_le_add_right
        (mul_le_mul_of_nonneg_left ih ha.1.le) _).trans ht)
  refine ⟨4/l^2*M,by positivity,fun k => ?_⟩
  have hb (D) : R.drift C m D k ^ 2 ≤ 4/l^2 * C.walkExp m l k D :=
    square_by_exp hl (C.drift_nonneg _ _ _)
  have he := (C.walkExp_mean m l k).1.const_mul (4/l^2)
  have hi : Integrable (fun D => R.drift C m D k ^ 2) R.stream :=
    he.mono' ((C.drift_meas _ _).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun D => (abs_of_nonneg (sq_nonneg _)).le.trans (hb D))
  refine ⟨hi,(integral_mono hi he hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hE k) (by positivity)

end Control
end OWMR.Retail
