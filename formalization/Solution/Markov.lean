module

public import Solution.Shape

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem vanish_by_moment {X : ℕ → Type} [∀ L, MeasurableSpace (X L)]
    {μ : (L : ℕ) → Measure (X L)} [∀ L, IsFiniteMeasure (μ L)]
    {s : (L : ℕ) → Set (X L)} {f : (L : ℕ) → X L → ℝ} (hi : ∀ L, Integrable (f L) (μ L))
    (hp : ∀ L, ∀ x, 0 ≤ f L x) (ht : Tendsto (fun L => ∫ x, f L x ∂μ L) atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) (hs : ∀ᶠ L in atTop, ∀ᵐ x ∂μ L, x ∈ s L → b ≤ f L x) :
    Tendsto (fun L => μ L (s L)) atTop (𝓝 0) := by
  have h := ht.div_const b
  rw [zero_div] at h
  have he : Tendsto (fun L => (μ L).real (s L)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun L => measureReal_nonneg) ?_
    filter_upwards [hs] with L hL
    rw [le_div_iff₀ hb, mul_comm]
    exact (mul_le_mul_of_nonneg_left (real_mono_ae (t := {x | b ≤ f L x}) hL) hb.le).trans
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hp L)) (hi L) b)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_zero]
    using ENNReal.tendsto_ofReal he

variable (R : Retail) {c p : R.Vec}

theorem row_concentrates (hc : R.Powers c p) (i : Fin R.n) :
    R.Concentrates (R.normalized c p) (R.row i) (R.d * p i / (∑ k, p k)) := by
  have (L : ℕ) := R.normalized_prob hc L
  intro ε he
  let θ := fun L : ℕ => R.d * L * p i / R.shape p L
  let a := R.d * p i / (∑ k, p k)
  refine vanish_by_moment (f := fun L x => (R.row i L x - θ L)^2)
    (fun L => (R.variance_row hc i L).1) (fun L x => sq_nonneg _) (R.var_limit hc i)
    (sq_pos_of_pos (half_pos he)) ?_
  filter_upwards [(R.mean_row_limit hc i).eventually (Metric.ball_mem_nhds _ (half_pos he))]
    with L hL
  change dist (θ L) a < ε/2 at hL
  refine Eventually.of_forall fun x hx => ?_
  change ε ≤ |R.row i L x - a| at hx
  rw [← Real.dist_eq] at hx
  rw [← sq_abs (R.row i L x - θ L), ← Real.dist_eq]
  exact pow_le_pow_left₀ (half_pos he).le (by linarith [dist_triangle (R.row i L x) (θ L) a]) 2

theorem squareSum_nonneg (L : ℕ) (x : Fin L → R.Vec) : 0 ≤ R.squareSum L x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem squareSum_entry (L : ℕ) (x : Fin L → R.Vec) (j : Fin L) (i : Fin R.n) :
    x j i ^ 2 ≤ R.squareSum L x := by
  exact (Finset.single_le_sum (f := fun i => x j i ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun j => ∑ i, x j i ^ 2)
      (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j))

theorem smallBox_limit (hc : R.Powers c p) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun L => R.normalized c p L (R.smallBox L δ)ᶜ) atTop (𝓝 0) := by
  have (L : ℕ) := R.normalized_prob hc L
  refine vanish_by_moment (fun L => (R.mean_squareSum hc L).1) R.squareSum_nonneg
    (R.squares_limit hc) (sq_pos_of_pos hδ) (Eventually.of_forall fun L => ?_)
  filter_upwards [R.normalized_ae c p L] with x hx
  intro h
  refine le_of_not_gt fun hlt => h (fun j i => ⟨hx.2 j i, le_of_not_gt fun hh => ?_⟩)
  exact hlt.not_ge ((pow_le_pow_left₀ hδ.le hh.le 2).trans (R.squareSum_entry L x j i))

theorem dirichlet_proof : R.dirichletGoal :=
  fun _ _ hc => ⟨R.squares_limit hc, R.row_concentrates hc, R.smallBox_limit hc⟩

end OWMR.Retail
