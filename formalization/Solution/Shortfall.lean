module

public import Solution.Laplace

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem limit_rare (r : ℝ) : Tendsto (fun L => R.rare L r) atTop (𝓝 0) := by
  have h := R.laplace_mem zero_lt_one
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one h.1.le h.2).const_mul (Real.exp (1*r))
  rw [mul_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun L => R.rare_nonneg L _) (fun L => R.rare_le L r zero_lt_one)

/-- Summability of the finite-word estimates suffices, without any
regularity of a demand density or an additional law of large numbers. -/
theorem eventually_above (r : ℝ) :
    ∀ᵐ D ∂R.stream, ∀ᶠ L in atTop, r < R.T L (fun j => D j.val) := by
  let s := fun L : ℕ => (fun D : ℕ → R.Vec => fun j : Fin L => D j.val) ⁻¹'
    {w | R.T L w ≤ r}
  have h := R.laplace_mem zero_lt_one
  have hs := (summable_geometric_of_lt_one h.1.le h.2).mul_left (Real.exp (1*r))
  have hu : ∀ L : ℕ, R.stream (s L) ≤ ENNReal.ofReal (Real.exp (1*r) * R.laplace 1 ^ L) := by
    intro L
    have hpre : Measurable (fun D : ℕ → R.Vec => fun j : Fin L => D j.val) := by fun_prop
    unfold s
    rw [← Measure.map_apply hpre (R.measurable_rare L r),
      R.stream_words Fin.val_injective]
    have hi := ENNReal.ofReal_le_ofReal (R.rare_le L r zero_lt_one)
    rwa [rare, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hi
  have ht := tsum_le_tsum (f := fun L => R.stream (s L))
    (g := fun L => ENNReal.ofReal (Real.exp (1*r) * R.laplace 1 ^ L)) hu
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun L => mul_nonneg (Real.exp_pos _).le
    (pow_nonneg h.1.le _)) hs] at ht
  have hb := ae_eventually_notMem (μ := R.stream) (s := s)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)
  exact hb.mono fun D hD => hD.mono fun _ hh => lt_of_not_ge hh

theorem T_atTop :
    ∀ᵐ D ∂R.stream, Tendsto (fun L : ℕ => R.T L (fun j => D j.val)) atTop atTop := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => R.eventually_above n] with D hD
  refine tendsto_atTop.mpr fun r => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact (hD n).mono fun _ h => (hn.trans h).le

theorem shortfall_proof : R.shortfallGoal :=
  ⟨fun L w => ⟨R.T_eq L w, R.Z_eq L w⟩, fun L => ⟨R.EZ_pos L, R.integrable_Z L⟩,
    R.rare_zero, R.short_zero, R.T_atTop⟩

end OWMR.Retail
