module

public import Solution.DriftRate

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

theorem stream_day (R : Retail) {f : (ℕ → R.Vec) → ℝ} (hm : Measurable f) {k : ℕ}
    (ha : ∀ D E, (∀ j < k, D j = E j) → f D = f E) :
    MeasurePreserving (fun D => (f D,D k)) R.stream ((R.stream.map f).prod R.day) := by
  have hp : MeasurePreserving Prod.snd (R.experiment trivialSeed) R.stream := measurePreserving_snd
  have he := R.adapted_day (R.stream_adapted trivialSeed hm ha)
  rw [← hp.map_eq,Measure.map_map hm measurable_snd]
  refine ⟨hm.prodMk (measurable_pi_apply _),?_⟩
  rw [Measure.map_map (hm.prodMk (measurable_pi_apply k)) measurable_snd]
  exact he.map_eq

theorem independent_product (R : Retail) {f : (ℕ → R.Vec) → ℝ} (hm : Measurable f) {k : ℕ}
    (ha : ∀ D E, (∀ j < k, D j = E j) → f D = f E) (hi : Integrable f R.stream)
    {g : R.Vec → ℝ} (hg : Integrable g R.day) :
    Integrable (fun D => f D * g (D k)) R.stream ∧
    (∫ D, f D * g (D k) ∂R.stream) = (∫ D, f D ∂R.stream) * ∫ d, g d ∂R.day := by
  have hp := R.stream_day hm ha
  have hf : Integrable id (R.stream.map f) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr hi
  have hj := hf.mul_prod hg
  refine ⟨(hp.integrable_comp hj.aestronglyMeasurable).mpr hj,?_⟩
  have he := pull_mean hp hj
  rw [integral_prod_mul,integral_map hm.aemeasurable hf.aestronglyMeasurable] at he
  exact he

namespace Control
variable (C)

theorem drift_next (m : ℕ) (D : ℕ → R.Vec) (k : ℕ) :
    R.drift C m D (k+1) = max (R.drift C m D k + jump C m (D k)) 0 := rfl

theorem drift_meas (m k : ℕ) : Measurable (fun D => R.drift C m D k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact (ih.add ((meas_jump C m).comp (measurable_pi_apply k))).max measurable_const

theorem drift_agree (m k : ℕ) (D E : ℕ → R.Vec) (he : ∀ j < k, D j = E j) :
    R.drift C m D k = R.drift C m E k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [C.drift_next,C.drift_next,he k (by omega),ih fun _ h => he _ (by omega)]

theorem drift_nonneg (m : ℕ) (D : ℕ → R.Vec) (k : ℕ) : 0 ≤ R.drift C m D k := by
  cases k with
  | zero => exact zero_le_one
  | succ k => exact le_max_right _ _

def walkExp (m : ℕ) (l : ℝ) (k : ℕ) (D : ℕ → R.Vec) := Real.exp (l * R.drift C m D k)

theorem walkExp_meas (m : ℕ) (l : ℝ) (k : ℕ) : Measurable (C.walkExp m l k) :=
  Real.measurable_exp.comp (measurable_const.mul (C.drift_meas _ _))

theorem walkExp_step (m : ℕ) (l : ℝ) (k : ℕ) (D : ℕ → R.Vec) :
    C.walkExp m l (k+1) D ≤ 1 + C.walkExp m l k D * jumpExp C m l (D k) := by
  unfold walkExp jumpExp
  rw [C.drift_next,← Real.exp_add,← mul_add]
  rcases le_total (R.drift C m D k + jump C m (D k)) 0 with h|h
  · rw [max_eq_right h,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [max_eq_left h]
  exact le_add_of_nonneg_left zero_le_one

end Control
end OWMR.Retail
