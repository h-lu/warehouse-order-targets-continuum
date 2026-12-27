module

public import Solution.Restore

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

theorem cauchy_scalars {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i^2 := by
  simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) f

theorem trunc_neg (x : ℝ) : trunc (-x) = trunc x := by simp [trunc]

theorem trunc_small {x : ℝ} (hx : |x| ≤ 1) : trunc x = |x| := min_eq_right hx

theorem trunc_split {n : ℕ} {v : Fin n → ℝ} {p : ℝ} (hp : |p|/2 ≤ |∑ i, v i|) :
    trunc p ^ 2 ≤ 4 * (n : ℝ) * ∑ i, trunc (v i)^2 := by
  have h : trunc p ≤ 2 * ∑ i, trunc (v i) := by
    by_cases hh : ∀ i, |v i| ≤ 1
    · simp_rw [trunc_small (hh _)]
      linarith [trunc_abs p,Finset.abs_sum_le_sum_abs v Finset.univ]
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have hu := Finset.single_le_sum (f := fun i => trunc (v i))
      (fun i _ => trunc_nonneg _) (Finset.mem_univ i)
    rw [show trunc (v i) = 1 from min_eq_left hi.le] at hu
    linarith [trunc_le p]
  have hc := cauchy_scalars Finset.univ (fun i => trunc (v i))
  rw [Finset.card_univ,Fintype.card_fin] at hc
  exact (pow_le_pow_left₀ (trunc_nonneg _) h 2).trans (by linarith)

theorem discrepancy_bounds (R : Retail) (κ : ℝ) (u : R.Joint L) (t : ℕ) :
    R.discrepancy κ u t ∈ Icc 0 (trunc ((u t).1.1.2.2 - (u t).1.2.2.2)^2) := by
  unfold discrepancy
  dsimp only
  split <;> exact ⟨by positivity,by first | exact le_rfl | exact sq_nonneg _⟩

theorem discrepancy_mem (R : Retail) (κ : ℝ) (u : R.Joint L) (t : ℕ) :
    R.discrepancy κ u t ∈ Icc 0 1 :=
  ⟨(R.discrepancy_bounds _ _ _).1,(R.discrepancy_bounds _ _ _).2.trans
    ((trunc_sq _).trans (trunc_le _))⟩

@[fun_prop] theorem cont_quantity (R : Retail) :
    Continuous (R.quantity (L := L)) := R.cont_order

@[fun_prop] theorem cont_midPair (R : Retail) (j : ℕ) :
    Continuous (fun u : R.Joint L => R.midPair u j) := by unfold midPair; fun_prop

@[fun_prop] theorem measurable_discrepancy (R : Retail) (κ : ℝ) (t : ℕ) :
    Measurable (fun u : R.Joint L => R.discrepancy κ u t) := by
  unfold discrepancy
  dsimp only
  refine Measurable.ite (measurableSet_le measurable_const ?_) ?_ measurable_const
  · exact (R.cont_quantity.measurable.comp (measurable_pi_apply t).fst.fst).max
      (R.cont_quantity.measurable.comp (measurable_pi_apply t).fst.snd)
  · unfold trunc; fun_prop

theorem discrepancy_integrable (R : Retail) {Q : Measure (R.Joint L)} [IsFiniteMeasure Q] (κ : ℝ) (t : ℕ) :
    Integrable (fun u => R.discrepancy (L := L) κ u t) Q :=
  Integrable.of_bound (R.measurable_discrepancy _ _).aestronglyMeasurable 1
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (R.discrepancy_mem _ _ _).1]
      exact (R.discrepancy_mem _ _ _).2)

end OWMR.Retail
