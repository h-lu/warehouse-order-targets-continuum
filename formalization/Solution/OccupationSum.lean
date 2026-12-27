module

public import Solution.WindowNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem shifted_sum_le {n j H : ℕ} (hn : j+n ≤ H) (f : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range n, f (i+j) ≤ ∑ i ∈ Finset.range H, f i := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hn))
  rw [Finset.sum_range_add]
  exact le_add_left (Finset.sum_le_sum fun i _ => by rw [add_comm])

variable (R : Retail) {L : ℕ+} {Q : Measure (R.Process L)} {h : ℝ} {H : ℕ}

instance marginal_prob (Q : Measure (R.Process L)) [IsProbabilityMeasure Q] (t : ℕ) :
    IsProbabilityMeasure (R.marginal Q t) :=
  ⟨by rw [marginal,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem occ_apply (Q : Measure (R.Process L)) (H : ℕ) (B : Set (R.Pair L)) :
    R.occupation H Q B =
      (∑ j ∈ Finset.range (retained L H), R.marginal Q (j+1) B) / (retained L H : ℝ≥0∞) := by
  rw [occupation,smul_apply,sum_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]

theorem occ_prob (Q : Measure (R.Process L)) [IsProbabilityMeasure Q] (hn : 0 < retained L H) :
    IsProbabilityMeasure (R.occupation H Q) := by
  constructor
  rw [R.occ_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

theorem occ_lintegral (Q : Measure (R.Process L)) (H : ℕ) (f : R.Pair L → ℝ≥0∞) :
    (∫⁻ x, f x ∂R.occupation H Q) =
      (∑ j ∈ Finset.range (retained L H), ∫⁻ x, f x ∂R.marginal Q (j+1)) /
        (retained L H : ℝ≥0∞) := by
  rw [occupation,lintegral_smul_measure,lintegral_finsetSum_measure,smul_eq_mul,ENNReal.div_eq_inv_mul]

theorem occ_integral (Q : Measure (R.Process L)) (H : ℕ) (f : R.Pair L → ℝ)
    (hf : ∀ j, Integrable f (R.marginal Q j)) :
    (∫ x, f x ∂R.occupation H Q) =
      (∑ j ∈ Finset.range (retained L H), ∫ x, f x ∂R.marginal Q (j+1)) /
        (retained L H : ℝ) := by
  rw [occupation,integral_smul_measure,integral_finsetSum_measure (fun j _ => hf (j+1)),
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,inv_mul_eq_div]

theorem occ_cost_le (h : ℝ) (Q : Measure (R.Process L)) (hn : 0 < retained L H) :
    R.lawCost h (R.occupation H Q) ≤ R.processCost h Q H / (retained L H : ℝ≥0∞) := by
  rw [lawCost,R.occ_lintegral]
  exact ENNReal.div_le_div_right (shifted_sum_le (j := 1) (n := retained L H)
    (H := H) (by unfold retained at *; omega) (fun t => R.lawCost h (R.marginal Q t))) _

def stage (h : ℝ) (t : ℕ) (u : R.Process L) : ℝ≥0∞ :=
  ENNReal.ofReal (R.cost h (u t).1.1 (u t).1.2)

@[fun_prop] theorem measurable_stage (h : ℝ) (t : ℕ) :
    Measurable (R.stage (L := L) h t) :=
  ((R.cont_cost h).measurable.comp (measurable_pi_apply t).fst).ennreal_ofReal

theorem window_estimate (hh : h ∈ R.rates) (hf : R.FreeLaw Q) (t : ℕ) :
    (∫⁻ q, ENNReal.ofReal ‖q‖ ∂R.marginal Q (t+1)) ≤
      ENNReal.ofReal (R.windowConst L h) *
        (1 + R.lawCost h (R.marginal Q t) + R.lawCost h (R.marginal Q (t+1)) +
          R.lawCost h (R.marginal Q (t+1+(L:ℕ)))) := by
  have := hf.1.1
  let g := fun u : R.Process L => 1 + R.stage h t u + R.stage h (t+1) u + R.stage h (t+1+(L:ℕ)) u
  have hg : Measurable g := by unfold g; fun_prop
  have he : (∫⁻ u, g u ∂Q) = 1 + R.lawCost h (R.marginal Q t) +
      R.lawCost h (R.marginal Q (t+1)) + R.lawCost h (R.marginal Q (t+1+(L:ℕ))) := by
    unfold g
    rw [lintegral_add_right _ (R.measurable_stage _ _),lintegral_add_right _
      (R.measurable_stage _ _),lintegral_add_right _ (R.measurable_stage _ _),lintegral_const,
      measure_univ,mul_one,R.marginal_cost,R.marginal_cost,R.marginal_cost]
    rfl
  rw [← he,← lintegral_const_mul _ hg,marginal,lintegral_map (by fun_prop) (by fun_prop)]
  apply lintegral_mono_ae
  filter_upwards [hf.2,R.fresh_ae hf.1] with u hu hd
  have hn (j : ℕ) := R.cost_nonneg hh (hu j).2.1
  have hw := R.window_norm (x := fun j => (u j).1) (D := fun j => (u j).2) hh hd
    (fun j => ⟨(hu j).1,(hu j).2.1⟩) (fun j => (hu j).2.2) t
  refine (ENNReal.ofReal_le_ofReal hw).trans ?_
  dsimp only
  rw [ENNReal.ofReal_mul (R.windowConst_pos L hh).le,ENNReal.ofReal_add
    (add_nonneg (add_nonneg zero_le_one (hn _)) (hn _)) (hn _),
    ENNReal.ofReal_add (add_nonneg zero_le_one (hn _)) (hn _),
    ENNReal.ofReal_add zero_le_one (hn _),ENNReal.ofReal_one]
  exact le_rfl

end OWMR.Retail
