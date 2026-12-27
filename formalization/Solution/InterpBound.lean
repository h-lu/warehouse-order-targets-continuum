module

public import Solution.CellMean

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {s : R.State L} {x y : ℝ} {n j : ℕ} {D : ℕ → R.Vec}
  {r K : ℝ} {f : ℝ → ℝ}

theorem quadratic_dual {m d K a b : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < K) (ha : 0 ≤ a)
    (he : ∀ r : ℝ, 0 ≤ r → m*(2*r*a) ≤ r^2*(d*K) + d*b) :
    m^2/(d^2*K) * a^2 ≤ b := by
  have ht := he (m*a/(d*K)) (by positivity)
  field_simp at ht ⊢
  linarith

instance WordData.finiteRect (W : R.WordData C) : IsFiniteMeasure (volume.restrict W.rect) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

namespace Test
variable (T : R.Test C f) (A : R.Varying W) (H : R.Ready h C)
include T A H

theorem mesh_mean (hn : 1 ≤ n) (hr : 0 ≤ r) :
    volume.real W.rect * (2*r*(∫ x in W.interval, f x)) ≤
      r^2*(∫ w in W.rect, W.meshCost n w) +
        (W.β-W.α)*(∫ w in W.rect, f (W.interpolate n w)^2) := by
  have hi : IntegrableOn (W.meshCost n) W.rect := (A.mesh_cont hn).integrableOn_compact isCompact_Icc
  obtain ⟨hj,he⟩ := A.resample (((T.interp A H hn).pow 2).integrableOn_compact isCompact_Icc)
  have hl := integral_mono_ae (integrable_const (2*r*(∫ x in W.interval, f x)))
    ((hi.const_mul (r^2)).add hj)
    ((ae_restrict_mem W.rect_closed.measurableSet).mono fun _ hw => T.fiber A H hn hw hr)
  simp only [Pi.add_apply] at hl
  rwa [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,integral_add
    (hi.const_mul _) hj,integral_const_mul,he] at hl

theorem mesh_mass (hn : 1 ≤ n) (hk : 0 < K) (hu : W.energy n ≤ K) :
    (volume.real W.rect)^2 / ((W.β-W.α)^2 * K) * (∫ x in W.interval, f x)^2 ≤
      ∫ w in W.rect, f (W.interpolate n w)^2 := by
  have hp := sub_pos.mpr A.width_pos
  rw [W.energy_eq,div_le_iff₀ hp,mul_comm K] at hu
  refine quadratic_dual A.rect_volume hp hk (T.int_nn A) (fun r hr => ?_)
  exact (T.mesh_mean A H hn hr).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hu (sq_nonneg r)) _)

theorem interp_lim :
    Tendsto (fun n => ∫ w in W.rect, f (W.interpolate n w)^2) atTop
      (𝓝 (∫ w in W.rect, f (W.P w)^2)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (T.1.pow 2)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const _) ?_
  · exact (eventually_ge_atTop 1).mono fun n hn =>
      ((T.interp A H hn).pow 2).aestronglyMeasurable W.rect_closed.measurableSet
  · exact (eventually_ge_atTop 1).mono fun n hn =>
      (ae_restrict_mem W.rect_closed.measurableSet).mono fun _ hw => hB _ (A.interp_mem H hn hw)
  filter_upwards [ae_restrict_mem W.rect_closed.measurableSet] with w hw
  have ht : Tendsto (fun n => W.interpolate n w) atTop (𝓝 (W.P w)) :=
    Metric.tendsto_nhds.mpr fun ε he => (A.uniform_interp ε he).mono fun n hn =>
      (Real.dist_eq _ _).trans_lt (hn w hw)
  exact ((T.1.pow 2) _ (A.p_mem H hw)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,(eventually_ge_atTop 1).mono fun _ hn => A.interp_mem H hn hw⟩)

end Test

theorem interpolation_proof (R : Retail) : R.interpolationGoal := by
  rintro L h C H W A ⟨K,hk,hu⟩
  have hp := sub_pos.mpr A.width_pos
  have hm := A.rect_volume
  refine ⟨(volume.real W.rect)^2/((W.β-W.α)^2*K),by positivity,fun f T => ?_⟩
  have ht := fun n hn => T.mesh_mass A H hn hk (hu n hn)
  exact ⟨ht,ge_of_tendsto (T.interp_lim A H) ((eventually_ge_atTop 1).mono ht)⟩

end OWMR.Retail
