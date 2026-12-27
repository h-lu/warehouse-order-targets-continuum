module

public import Solution.FinitePolicy

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β B : ℝ} {s : R.State L} {a : R.Action}

theorem mean_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {c : ℝ} (hi : Integrable f μ) (h : ∀ᵐ x ∂μ, f x ≤ c) :
    (∫ x, f x ∂μ) ≤ c := by
  simpa using integral_mono_ae hi (integrable_const c) h

theorem le_mean {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {c : ℝ} (hi : Integrable f μ) (h : ∀ᵐ x ∂μ, c ≤ f x) :
    c ≤ (∫ x, f x ∂μ) := by
  simpa using integral_mono_ae (integrable_const c) hi h

theorem front_norm (s : R.State L) : |R.front s| ≤ ‖s.2‖ :=
  norm_le_pi_norm s.2 ⟨0,L.pos⟩

theorem back_norm (s : R.State L) : |R.back s| ≤ ‖s.2‖ :=
  norm_le_pi_norm s.2 ⟨_,Nat.sub_lt L.pos Nat.zero_lt_one⟩

theorem norm_day {D : R.Vec} (hD : D ∈ R.box) : ‖D‖ ≤ R.total :=
  (pi_norm_le_iff_of_nonneg R.total_pos.le).mpr fun i =>
    (abs_of_nonneg (hD.1 i)).le.trans ((R.coord_le_sum hD.1 _).trans (R.sum_le_total hD))

theorem norm_next (hs : ‖s.2‖ ≤ B) (ha : ‖a‖ ≤ B) {D : R.Vec} (hD : D ∈ R.box) :
    ‖R.nextState s a D‖ ≤ B + R.total := by
  rw [Prod.norm_def]
  refine max_le ((norm_add_le a.1 D).trans
    (add_le_add ((norm_fst_le a).trans ha) (R.norm_day hD)))
    ((pi_norm_le_iff_of_nonneg (add_nonneg ((norm_nonneg _).trans hs) R.total_pos.le)).mpr
      fun j => ?_)
  simp only [nextState,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_
    ((abs_of_nonneg (R.sum_nonneg hD.1)).le.trans (R.sum_le_total hD)))
  split
  · exact (norm_le_pi_norm s.2 _).trans hs
  · exact (norm_snd_le a).trans ha

def slope (h : ℝ) := (∑ i, (R.P i + h)) + h

theorem ref_nonneg (h : ℝ) : 0 ≤ R.refCost h :=
  Finset.sum_nonneg fun i _ => R.Gi_nonneg i _

theorem slope_nonneg (hh : h ∈ R.rates) : 0 ≤ R.slope h :=
  add_nonneg (Finset.sum_nonneg fun i _ =>
    add_nonneg (R.positive i).2.2.le hh.1.le) hh.1.le

theorem cost_bound (hh : h ∈ R.rates) (hs : R.Reduced s) (ha : R.Allowed s a)
    (hb : |R.front s| ≤ B) (hv : ∀ i, a.1 i ≤ B) :
    R.cost h s a ≤ R.refCost h + R.slope h * B := by
  refine (R.growth_proof L h hh s hs a ha).2.2.2.2.trans ?_
  rw [slope,add_mul,Finset.sum_mul,← add_assoc]
  exact add_le_add (add_le_add_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hv i) (add_nonneg (R.positive i).2.2.le hh.1.le)) _)
    (mul_le_mul_of_nonneg_left hb hh.1.le)

theorem cost_state_bound (hh : h ∈ R.rates) (hs : R.Reduced s) (ha : R.Allowed s a) :
    R.cost h s a ≤ R.refCost h + R.slope h * ‖s‖ :=
  R.cost_bound hh hs ha ((R.front_norm s).trans (norm_snd_le s)) (fun i =>
    (ha.1.2 i).trans ((le_abs_self _).trans ((norm_le_pi_norm s.1 i).trans (norm_fst_le s))))

def linearBound (h β B : ℝ) :=
  (R.refCost h + R.slope h * B + β * R.slope h * R.total / (1-β)) / (1-β)

theorem linear_rec (h : ℝ) (hβ : β < 1) (B : ℝ) :
    R.refCost h + R.slope h * B + β * R.linearBound h β (B+R.total) =
      R.linearBound h β B := by
  unfold linearBound
  have h0 := (sub_pos.mpr hβ).ne'
  field_simp
  ring

theorem iter_bound (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (n : ℕ)
    (hs : R.Reduced s) (hb : ‖s‖ ≤ B) : R.iter h β n s ≤ R.linearBound h β B := by
  have hp := R.slope_nonneg hh
  induction n generalizing s B with
  | zero =>
    have := hβ.1
    have := sub_pos.mpr hβ.2
    have := (norm_nonneg _).trans hb
    have := R.total_pos
    have := R.ref_nonneg h
    simp only [iter,linearBound]
    positivity
  | succ n ih =>
    have ha := R.no_action hs
    refine ((R.iter_spec h β n hs).1 _ ha).trans (le_trans ?_ (R.linear_rec h hβ.2 B).le)
    refine add_le_add ((R.cost_state_bound hh hs ha.1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hb hp) _)) (mul_le_mul_of_nonneg_left
      (mean_le (R.next_integrable (R.iter_cont h β n) hs ha.1)
        (R.day_ae.mono fun D hd => ih (R.next_reduced hs ha.1 hd) ?_)) hβ.1)
    refine R.norm_next ((norm_snd_le s).trans hb) ?_ hd
    rw [Prod.norm_def]
    exact max_le ((norm_fst_le s).trans hb) ((R.back_norm s).trans ((norm_snd_le s).trans hb))

end OWMR.Retail
