module

public import Solution.Charge

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ} {ξ : R.Stock L} {π : R.Policy L z}

@[fun_prop] theorem cont_early (ξ : R.Stock L) (t : ℕ) (i : Fin R.n) :
    Continuous (fun D => R.early ξ D t i) := by
  unfold early
  fun_prop

theorem split_initial (ξ : R.Stock L) :
    R.initialCharge ξ = ∑ i, ∑ t ∈ Finset.range (R.lead i:ℕ),
      ∫⁻ D, ENNReal.ofReal (R.loss i (R.early ξ D t i)) ∂R.stream := by
  rw [initialCharge,lintegral_finsetSum _ (fun i _ => by fun_prop)]
  exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun _ _ => by fun_prop

theorem initial_finite (ξ : R.Stock L) : R.initialCharge ξ < ∞ := by
  rw [R.split_initial,lt_top_iff_ne_top,ENNReal.sum_ne_top]
  intro i _
  rw [ENNReal.sum_ne_top]
  intro t _
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((R.cont_loss i).comp (R.cont_early ξ t i)).aestronglyMeasurable
    (Eventually.of_forall fun D => R.loss_nonneg i _)).mpr (R.stream_integrable (by fun_prop))

theorem initial_paid (ξ : R.Stock L) (π : R.Policy L z) :
    R.initialCharge ξ = ∑ i, ∑ t ∈ Finset.range (R.lead i:ℕ), R.paid ξ π i t := by
  rw [R.split_initial]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t ht => ?_
  unfold paid
  simp_rw [R.early_eq ξ π _ i (Finset.mem_range.mp ht)]
  exact (measurePreserving_snd.lintegral_comp
    (f := fun D => ENNReal.ofReal (R.loss i (R.early ξ D t i))) (by fun_prop)).symm

theorem lead_le_longest (i : Fin R.n) : (R.lead i:ℕ) ≤ R.longest :=
  Finset.le_sup (f := fun i => (R.lead i:ℕ)) (Finset.mem_univ i)

theorem split_paid (ξ : R.Stock L) (π : R.Policy L z) (i : Fin R.n) {T : ℕ}
    (hT : R.longest ≤ T) :
    (∑ t ∈ Finset.range T, R.paid ξ π i t) =
      (∑ t ∈ Finset.range (R.lead i:ℕ), R.paid ξ π i t) +
      ∑ t ∈ Finset.range (T-(R.lead i:ℕ)), R.forecast ξ π i t := by
  have h := Finset.sum_range_add (R.paid ξ π i) (R.lead i:ℕ) (T-(R.lead i:ℕ))
  rw [Nat.add_sub_of_le ((R.lead_le_longest i).trans hT)] at h
  rw [h]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [Nat.add_comm, R.paid_lag]

theorem split_after_lag (hh : h ∈ R.rates) (hπ : R.Admissible univ ξ π)
    {T : ℕ} (hT : R.longest ≤ T) :
    R.N h ξ π T = (∑ t ∈ Finset.range T, R.rent h ξ π t) +
      (∑ i, ∑ t ∈ Finset.range (T-(R.lead i:ℕ)), R.forecast ξ π i t) + R.initialCharge ξ := by
  rw [R.split_N hh hπ,R.initial_paid ξ π]
  simp_rw [fun i => R.split_paid ξ π i hT]
  rw [Finset.sum_add_distrib,add_assoc]
  exact congrArg (_ + ·) (add_comm _ _)

theorem sandwich (hh : h ∈ R.rates) (hπ : R.Admissible univ ξ π)
    {T : ℕ} (hT : R.longest ≤ T) :
    R.M h ξ π (T-R.longest) ≤ R.N h ξ π T ∧ R.N h ξ π T ≤ R.M h ξ π T + R.initialCharge ξ := by
  rw [R.split_after_lag hh hπ hT,R.split_M hh hπ,R.split_M hh hπ]
  have hs (i : Fin R.n) := R.lead_le_longest i
  constructor
  · refine le_trans ?_ le_self_add
    exact add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le _ _)))
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.range_mono
        (Nat.sub_le_sub_left (hs i) _)))
  · exact add_le_add_left (add_le_add_right (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le _ _))) _) _

theorem averages_equal (hh : h ∈ R.rates) (hπ : R.Admissible univ ξ π) :
    upperAverage (R.M h ξ π) = upperAverage (R.N h ξ π) ∧
    lowerAverage (R.M h ξ π) = lowerAverage (R.N h ξ π) := by
  have h1 := shift_averages (M := R.M h ξ π) (N := R.N h ξ π) (k := R.longest)
    ENNReal.zero_ne_top (Eventually.of_forall fun t => by
      simpa only [Nat.add_sub_cancel,add_zero] using
        (R.sandwich hh hπ (Nat.le_add_left R.longest t)).1)
  have h2 := shift_averages (M := R.N h ξ π) (N := R.M h ξ π) (k := 0)
    (R.initial_finite ξ).ne ((eventually_ge_atTop _).mono fun _ ht => (R.sandwich hh hπ ht).2)
  exact ⟨le_antisymm h1.1 h2.1,le_antisymm h1.2 h2.2⟩

theorem sandwich_proof : R.sandwichGoal := by
  intro L h hh ξ hξ
  refine ⟨R.initial_finite ξ,fun z π hπ => ⟨?_,fun _ ht => R.sandwich hh hπ ht,
    (R.averages_equal hh hπ).1⟩⟩
  filter_upwards [hπ] with ω hω
  exact fun t => ⟨R.run_valid hξ π (fun k => (hω k).1) t, R.charge_nonneg hh (hω t).1 _,
    R.shifted_nonneg hh (hω t).1⟩

end OWMR.Retail
