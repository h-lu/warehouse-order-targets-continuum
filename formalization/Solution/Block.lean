module

public import Solution.Sandwich

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {z : Seed}

def cumulative (D : ℕ → R.Vec) (t : ℕ) : R.Vec := ∑ k ∈ Finset.range t, D k

@[simp] theorem cum_zero (D : ℕ → R.Vec) : R.cumulative D 0 = 0 := by simp [cumulative]

theorem cum_step (D : ℕ → R.Vec) (t : ℕ) :
    R.cumulative D (t+1) = R.cumulative D t + D t := Finset.sum_range_succ _ _

theorem cum_add (D : ℕ → R.Vec) (t k : ℕ) :
    R.cumulative D (t+k) = R.cumulative D t + ∑ j : Fin k, D (t+j.val) := by
  unfold cumulative
  rw [Finset.sum_range_add, Fin.sum_univ_eq_sum_range (fun j => D (t+j))]

theorem cum_mono {D : ℕ → R.Vec} (hD : ∀ t, D t ∈ R.box) : Monotone (R.cumulative D) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [R.cum_step]
  exact le_add_of_nonneg_right (hD n).1

theorem cum_nonneg {D : ℕ → R.Vec} (hD : ∀ t, D t ∈ R.box) (t : ℕ) :
    0 ≤ R.cumulative D t :=
  (R.cum_zero D).ge.trans (R.cum_mono hD (Nat.zero_le _))

theorem cum_adapted (z : Seed) (t : ℕ) :
    Measurable[R.info z t] (fun ω => R.cumulative ω.2 t) :=
  Finset.measurable_fun_sum (m := R.info z t) (f := fun i ω => ω.2 i) (Finset.range t) (fun _ hi =>
    R.demand_adapted _ (Finset.mem_range.mp hi))

def fullBlock (c : ℝ) (k : ℕ) : Set (Fin k → R.Vec) :=
  {w | ∀ i, c < (∑ j, w j) i}

theorem fullBlock_open (c : ℝ) (k : ℕ) : IsOpen (R.fullBlock c k) := by
  unfold fullBlock
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (show Continuous (fun w : Fin k → R.Vec => (∑ j, w j) i) by fun_prop)

theorem fullBlock_pos (c : ℝ) (n : ℕ) :
    ∃ k, n < k ∧ 0 < R.words k (R.fullBlock c k) := by
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop n).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const R.d_pos).eventually
      (eventually_gt_atTop c))).exists
  have hA : (fun _ => R.A) ∈ (R.words k).support := by
    rw [R.words_support]
    exact fun _ => ⟨R.A_nonneg, le_rfl⟩
  refine ⟨k,hk,(Measure.mem_support_iff_forall _).mp hA _ ((R.fullBlock_open c k).mem_nhds ?_)⟩
  intro i
  simpa [Finset.sum_apply] using
    (lt_of_lt_of_le hk' (mul_le_mul_of_nonneg_left (R.d_le i) (Nat.cast_nonneg k)))

theorem block_product {t k : ℕ} {B : Set (z.Ω × (ℕ → R.Vec))}
    (hb : MeasurableSet[R.info z t] B) {s : Set (Fin k → R.Vec)} (hs : MeasurableSet s) :
    R.experiment z (B ∩ {ω | (fun j : Fin k => ω.2 (t+j.val)) ∈ s}) =
      R.experiment z B * R.words k s := by
  obtain ⟨b,hbm,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hb
  have he := (R.adapted_window (R.prior_adapted z t) k).measure_preimage
    (hbm.prod hs).nullMeasurableSet
  rw [Measure.prod_prod,Measure.map_apply (R.measurable_prior _ _) hbm] at he
  exact he

end OWMR.Retail
