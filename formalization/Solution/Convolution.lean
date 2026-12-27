module

public import Solution.Static

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {j : ℕ} {f : ℝ → ℝ}

/-- Expected function of the aggregate after a finite word, including the empty word. -/
def convolve (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  ∫ w, f (x + R.X j w) ∂R.words j

@[simp] theorem convolve_zero (f : ℝ → ℝ) : R.convolve f 0 = f := by
  ext x
  simp [convolve,X]

theorem convolve_succ (hf : Continuous f) (j : ℕ) (x : ℝ) :
    R.convolve f (j+1) x = ∫ D, R.convolve f j (x + ∑ i, D i) ∂R.day := by
  have h := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (j+1) => R.Vec) (fun _ => R.day) 0).symm
  let g := fun w => f (x + R.X (j+1) w)
  have hi : Integrable g (R.words (j+1)) := R.words_integrable (by unfold g; fun_prop)
  have he := (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  unfold convolve
  refine (h.integral_comp' g).symm.trans ((integral_prod _ he).trans ?_)
  simp only [Function.comp_apply,g,X,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.sum_univ_succ,add_assoc]
  rfl

theorem cont_convolve (hf : Continuous f) (j : ℕ) : Continuous (R.convolve f j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [← continuousOn_univ]
    simp_rw [show R.convolve f (j+1) = _ from funext (R.convolve_succ hf j)]
    exact R.day_continuous (f := fun q => R.convolve f j (q.1 + ∑ i, q.2 i))
      (ih.comp (by fun_prop)).continuousOn

def dailyDecay := ∫ D, Real.exp (-(∑ i, D i)) ∂R.day

theorem dailyDecay_mem : R.dailyDecay ∈ Ico 0 1 := by
  let g := fun D : R.Vec => Real.exp (-(∑ i, D i))
  have hc : Continuous g := by unfold g; fun_prop
  have hA : R.A ∈ R.day.support := by rw [R.day_support]; exact ⟨R.A_nonneg,le_rfl⟩
  have h := integral_strict_support (R.day_integrable hc) (integrable_const (1 : ℝ))
    (R.day_ae.mono fun _ hD => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (R.sum_nonneg hD.1)))
    hc continuous_const hA (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr R.total_pos))
  exact ⟨integral_nonneg fun _ => (Real.exp_pos _).le,by simpa [g,dailyDecay] using h⟩

theorem dailyDecay_pow (j : ℕ) :
    (∫ w, Real.exp (-(R.X j w)) ∂R.words j) = R.dailyDecay ^ j := by
  simp_rw [X,← Finset.sum_neg_distrib,Real.exp_sum]
  simpa [dailyDecay,words,← Finset.sum_neg_distrib,Real.exp_sum] using integral_fintype_prod_eq_prod (μ := fun _ : Fin j => R.day)
    (fun _ D => Real.exp (-(∑ i, D i)))

end OWMR.Retail
