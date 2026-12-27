module

public import Solution.TestValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {s : R.State L}
  {U V : R.State L → ℝ} {h β : ℝ} {π : R.Plan L z}

def present (h β : ℝ) (s : R.State L) (π : R.Plan L z) (t : ℕ) (V : R.State L → ℝ) : ℝ≥0∞ :=
  R.partialCost h β s π t +
    ∫⁻ ω, ENNReal.ofReal (β^t * V (R.path s π ω t).1) ∂R.experiment z

@[simp] theorem present_zero (h β : ℝ) (s : R.State L) (π : R.Plan L z) (V : R.State L → ℝ) :
    R.present h β s π 0 V = ENNReal.ofReal (V s) := by
  simp [present,partialCost,R.path_zero]

theorem partialCost_sum (h β : ℝ) (s : R.State L) (π : R.Plan L z) (t : ℕ) :
    R.partialCost h β s π t = ∑ j ∈ Finset.range t,
      ∫⁻ ω, ENNReal.ofReal (β^j * R.cost h (R.path s π ω j).1 (R.path s π ω j).2) ∂R.experiment z :=
  lintegral_finsetSum _ fun j _ => (measurable_const.mul
    ((R.cont_cost h).measurable.comp (R.measurable_path s π j))).ennreal_ofReal

theorem present_next (hv : R.TestValue V) (hh : h ∈ R.rates) (hβ : 0 ≤ β)
    (hπ : R.Follows R.Reduced R.Allowed s π) (t : ℕ) :
    R.present h β s π (t+1) V = R.partialCost h β s π t +
      ∫⁻ ω, ENNReal.ofReal (β^t * R.dp h β V (R.path s π ω t).1
        (R.path s π ω t).2) ∂R.experiment z := by
  rw [R.path_one hv hh hβ hπ t (pow_nonneg hβ t),present,R.partialCost_sum,
    Finset.sum_range_succ,pow_succ,add_assoc,R.partialCost_sum]

theorem present_le (hv : R.TestValue V) (hh : h ∈ R.rates) (hβ : 0 ≤ β)
    (hπ : R.Follows R.Reduced R.Allowed s π) (t : ℕ) (H : R.Stage h β U V) :
    R.present h β s π t U ≤ R.present h β s π (t+1) V := by
  rw [R.present_next hv hh hβ hπ]
  exact add_le_add_right (lintegral_mono_ae (hπ.mono fun ω hω => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (H.le _ (hω t).1 _ (hω t).2) (pow_nonneg hβ _)))) _

theorem present_eq (hv : R.TestValue V) (hh : h ∈ R.rates) (hβ : 0 ≤ β)
    (hπ : R.Follows R.Reduced R.Allowed s π) (t : ℕ)
    (he : ∀ᵐ ω ∂R.experiment z, U (R.path s π ω t).1 =
      R.dp h β V (R.path s π ω t).1 (R.path s π ω t).2) :
    R.present h β s π t U = R.present h β s π (t+1) V := by
  rw [R.present_next hv hh hβ hπ]
  exact congrArg (_ + ·) (lintegral_congr_ae (he.mono fun _ h' => congrArg
    (fun c => ENNReal.ofReal (β^t * c)) h'))

theorem iter_lower (hh : h ∈ R.rates) (hβ : 0 ≤ β)
    (hπ : R.Follows R.Reduced R.Allowed s π) (T : ℕ) :
    ENNReal.ofReal (R.iter h β T s) ≤ R.partialCost h β s π T := by
  have hl (t n : ℕ) :
      ENNReal.ofReal (R.iter h β (t+n) s) ≤ R.present h β s π t (R.iter h β n) := by
    induction t generalizing n with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_add]
      exact (ih (n+1)).trans (R.present_le (R.iter_test hh hβ n) hh hβ hπ t (R.iter_stage hh hβ n))
  simpa [present,iter] using hl T 0

theorem feedback_plan {F : ℕ → R.State L → R.Action} (hm : ∀ t, Measurable (F t))
    (z : Seed) :
    ∃ π : R.Plan L z, ∀ s ω t, (R.path s π ω t).2 = F t (R.path s π ω t).1 :=
  ⟨⟨fun t u => F t u.2.1,fun t => (hm t).comp measurable_snd.fst⟩,fun _ _ _ => rfl⟩

theorem follows_feedback {F : ℕ → R.State L → R.Action} (hs : R.Reduced s)
    (ha : ∀ t x, R.Reduced x → R.Allowed x (F t x))
    (he : ∀ᵐ ω ∂R.experiment z, ∀ t, (R.path s π ω t).2 = F t (R.path s π ω t).1) :
    R.Follows R.Reduced R.Allowed s π := by
  filter_upwards [he,R.experiment_ae z] with ω hω hd t
  dsimp only
  induction t with
  | zero => rw [hω,R.path_zero]; exact ⟨hs,ha _ _ hs⟩
  | succ t ih =>
    rw [hω (t+1),R.path_step]
    have hp := R.next_reduced ih.1 ih.2 (hd t)
    exact ⟨hp,ha _ _ hp⟩

end OWMR.Retail
