module

public import Solution.WaitSeries

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {x p : ℝ}

theorem Interior.wait_integral (H : R.Interior L) (p : ℝ) :
    Integrable (fun D => R.waitCost L (p + ∑ i, D i)) R.day :=
  R.day_integrable (H.wait_cont.comp (by fun_prop))

theorem wait_integral_zero (h : R.edge L ≤ p) :
    (∫ D, R.waitCost L (p + ∑ i, D i) ∂R.day) = 0 :=
  integral_eq_zero_of_ae (R.day_ae.mono fun _ hD =>
    wait_zero (h.trans (le_add_of_nonneg_right (R.sum_nonneg hD.1))))

theorem Interior.wait_compare (H : R.Interior L) (hp : p ≤ x) :
    let f := R.receipt L (R.threshold L)
    let y := f p - f (R.edge L) + ∫ D, R.waitCost L (p + ∑ i, D i) ∂R.day
    R.waitCost L x ≤ y ∧ (R.waitCost L x = y ↔ p = min x (R.edge L)) := by
  dsimp only
  rcases le_total (R.edge L) x with hx|hx
  · rw [min_eq_right hx,wait_zero hx]
    have hn := integral_nonneg (μ := R.day) (f := fun D =>
      R.waitCost L (p + ∑ i, D i)) (fun D => tsum_nonneg (H.delay_nonneg _))
    have hm := (H.best p).1
    refine ⟨add_nonneg (sub_nonneg.mpr hm) hn,fun he => (H.best p).2 (by linarith),?_⟩
    rintro rfl
    rw [wait_integral_zero le_rfl,sub_self,zero_add]
  · have he := integral_mono (H.wait_integral x) (H.wait_integral p)
      (fun _ => H.wait_anti (add_le_add_left hp _))
    rw [H.wait_rec x,waitGap,min_eq_right hx,min_eq_left hx]
    refine ⟨add_le_add (sub_le_sub_right
      (H.strict_decrease.antitoneOn (hp.trans hx) hx hp) _) he,fun h => ?_,fun h => by rw [h]⟩
    exact hp.eq_or_lt.resolve_right (fun ht => (add_lt_add_of_lt_of_le
      (sub_lt_sub_right (H.strict_decrease (hp.trans hx) hx ht) _) he).ne h)

theorem waiting_proof (R : Retail) : R.waitingGoal := by
  intro L H
  refine ⟨fun B => ⟨R.waitGap L (-B) * Real.exp B,R.dailyDecay,
    mul_nonneg (H.gap_nonneg _) (Real.exp_pos _).le,R.dailyDecay_mem,
    fun x => H.delay_bounds⟩,H.wait_cont,H.wait_anti,fun _ => wait_zero,
    fun x => ⟨H.delay_sum x,fun _ => H.wait_compare⟩⟩

end OWMR.Retail
