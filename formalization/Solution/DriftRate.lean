module

public import Solution.Grid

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

theorem Ready.negative_drift (H : R.Ready h C) : ∃ m, R.NegativeDrift C m := by
  have hp : 0 < R.day.real C.U := ENNReal.toReal_pos H.mass.ne' (measure_ne_top _ _)
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 ((1-R.day.real C.U)/R.day.real C.U))
  have hn := (max_lt_iff.mp hm)
  exact ⟨m,Nat.cast_pos.mp hn.1,(div_lt_iff₀' hp).mp hn.2⟩

def jump (C : R.Control L) (m : ℕ) (D : R.Vec) : ℝ := if D ∈ C.U then -(m:ℝ) else 1

def jumpExp (C : R.Control L) (m : ℕ) (l : ℝ) (D : R.Vec) : ℝ := Real.exp (l * jump C m D)

def jumpMean (C : R.Control L) (m : ℕ) (l : ℝ) : ℝ := ∫ D, jumpExp C m l D ∂R.day

theorem meas_jump (C : R.Control L) (m : ℕ) : Measurable (jump C m) :=
  Measurable.ite (R.open_rectangle C.lo C.hi).measurableSet measurable_const measurable_const

theorem jump_int (C : R.Control L) (m : ℕ) (l : ℝ) :
    Integrable (jumpExp C m l) R.day ∧
      jumpMean C m l = R.day.real C.U * (Real.exp (l * -(m:ℝ)) - Real.exp l) + Real.exp l := by
  let b := Real.exp (l * -(m:ℝ)) - Real.exp l
  have hm : MeasurableSet C.U := (R.open_rectangle _ _).measurableSet
  have he : jumpExp C m l = fun D => C.U.indicator (fun _ => b) D + Real.exp l := by
    funext D
    by_cases hd : D ∈ C.U <;> simp [jumpExp,jump,b,hd]
  have hi := (integrable_const (μ := R.day) b).indicator hm
  unfold jumpMean
  rw [he,integral_add hi (integrable_const _),integral_indicator_const b hm,integral_const]
  exact ⟨hi.add (integrable_const _),by simp [b]⟩

theorem jump_pos (C : R.Control L) (m : ℕ) (l : ℝ) : 0 < jumpMean C m l := by
  have he := strict_integral (integrable_const (0:ℝ)) (jump_int C m l).1
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (show 0 < R.day univ by simp) (Eventually.of_forall fun _ _ => Real.exp_pos _)
  simpa only [integral_zero,jumpMean] using he

theorem jump_small (H : R.NegativeDrift C m) : ∃ l : ℝ, 0 < l ∧ jumpMean C m l ∈ Ioo 0 1 := by
  have hd : HasDerivAt (jumpMean C m) (1-R.day.real C.U-R.day.real C.U * (m:ℝ)) 0 := by
    rw [funext (fun l => (jump_int C m l).2)]
    have hf := (((((hasDerivAt_id' (0:ℝ)).mul_const (-(m:ℝ))).exp).sub
      (Real.hasDerivAt_exp 0)).const_mul (R.day.real C.U)).add (Real.hasDerivAt_exp 0)
    convert hf using 1
    simp
    ring
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
  have hh := ht.eventually (gt_mem_nhds (sub_neg.mpr H.2))
  have hp : ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l := self_mem_nhdsWithin
  obtain ⟨l,hl,hf⟩ := (hp.and hh).exists
  have hl' : 0 < l := hl
  rw [slope_def_field,sub_zero,(jump_int _ _ 0).2] at hf
  refine ⟨l,hl',jump_pos _ _ _,?_⟩
  simpa using (div_lt_iff₀ hl').mp hf

end OWMR.Retail
