module

public import Solution.DriftCompare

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

variable (R) in
@[fun_prop] theorem measurable_differences (L : ℕ+) (i : ℤ) :
    Measurable (fun z : R.Process L × R.Process L => R.differences z.1 z.2 i) := by
  by_cases hi : 0 ≤ i
  · simp only [differences,ite_eq_left hi]
    exact R.cont_pack.measurable.comp (f := fun z : R.Process L × R.Process L =>
      (R.out (z.1 i.toNat).1 0 - R.out (z.2 i.toNat).1 0,
        (z.2 i.toNat).1.2.1 - (z.1 i.toNat).1.2.1)) (by fun_prop)
  simp only [differences,ite_eq_right hi]
  exact measurable_const

variable (R) in
@[fun_prop] theorem measurable_orderError (L : ℕ+) (i : ℤ) :
    Measurable (fun z : R.Process L × R.Process L => R.orderError z.1 z.2 i) := by
  unfold orderError
  split <;> fun_prop

def totalError (R : Retail) {L : ℕ+} (u v : R.Process L) (k : ℕ) :=
  ∑ i, |R.differences u v k i|

theorem totalError_nn (R : Retail) (u v : R.Process L) (k : ℕ) : 0 ≤ R.totalError u v k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

namespace Ready
variable (H : R.Ready h C)
include H

theorem totalError_meas (hj : 2 ≤ J) (s : R.State L) (k : ℕ) :
    Measurable (fun D => R.totalError (C.trajectory s D) (C.rounded J s D) k) := by
  have hm := (R.measurable_differences L k).comp
    ((H.reference_adapted.process s).prodMk ((H.grid_adapted hj).process s))
  exact Finset.measurable_fun_sum _ fun i _ => continuous_abs.measurable.comp ((measurable_pi_apply i).comp hm)

theorem totalError_bound (hm : R.NegativeDrift C m) (hj : 2 ≤ J)
    (hf : C.spacing J ≤ C.ρ/(m:ℝ)) (hs : s ∈ C.bandSet) (k : ℕ) (hd : R.InBox D) :
    R.totalError (C.trajectory s D) (C.rounded J s D) k ^ 2 ≤
      (8 * R.drift C m D k ^ 2 + 2) * C.spacing J ^ 2 := by
  have G := H.grid_run hj hs hd
  have h₁ : R.negError (C.trajectory s D) (C.rounded J s D) k ≤
      C.spacing J * R.drift C m D k := G.drift_compare hm hf k
  have h₂ := (G.err_all ((k:ℤ)-((L:ℕ):ℤ))).2
  have h₃ : R.totalError (C.trajectory s D) (C.rounded J s D) k ≤
      2 * (C.spacing J * R.drift C m D k) + C.spacing J := by
    rw [totalError,G.abs_total]
    linarith
  exact (pow_le_pow_left₀ (R.totalError_nn _ _ _) h₃ 2).trans
    (by linarith [sq_nonneg (2 * C.spacing J * R.drift C m D k - C.spacing J)])

theorem totalError_int (hm : R.NegativeDrift C m) (hj : 2 ≤ J)
    (hf : C.spacing J ≤ C.ρ/(m:ℝ)) (hs : s ∈ C.bandSet) (k : ℕ)
    (hi : Integrable (fun D => R.drift C m D k ^ 2) R.stream)
    (hb : (∫ D, R.drift C m D k ^ 2 ∂R.stream) ≤ B) :
    let sq := fun D => R.totalError (C.trajectory s D) (C.rounded J s D) k ^ 2
    Integrable sq R.stream ∧ (∫ D, sq D ∂R.stream) ≤ (8*B+2)*C.spacing J^2 := by
  intro sq
  have hu : Integrable (fun D => (8 * R.drift C m D k ^ 2 + 2) * C.spacing J ^ 2) R.stream :=
    (((hi.const_mul 8).add (integrable_const 2)).mul_const _)
  have he : ∀ᵐ D ∂R.stream, sq D ≤ (8 * R.drift C m D k ^ 2 + 2) * C.spacing J ^ 2 :=
    R.stream_ae.mono fun _ hd => H.totalError_bound hm hj hf hs k hd
  have ht : Integrable sq R.stream :=
    hu.mono' ((H.totalError_meas hj s k).pow_const _).aestronglyMeasurable
      (he.mono fun _ h => (abs_of_nonneg (sq_nonneg _)).le.trans h)
  refine ⟨ht,(integral_mono_ae ht hu he).trans ?_⟩
  rw [integral_mul_const,integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end Ready
end OWMR.Retail
