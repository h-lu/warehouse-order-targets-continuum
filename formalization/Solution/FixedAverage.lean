module

public import Solution.FixedSolution

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {h a c : ℝ} {V : R.State L → ℝ}
  {z : Seed} {π : R.Plan L z}

namespace FixedValue
variable (H : R.FixedValue h a c V) (hh : h ∈ R.rates) (ha : a ≤ 0)
  (hπ : R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π)
include H hπ

theorem plus (t : ℕ) : R.present h 1 s π t (R.fixedTest a V) + ENNReal.ofReal c =
    R.present h 1 s π t (R.fixedTest a (fun x => c+V x)) := by
  simp only [present,one_pow,one_mul,add_assoc]
  congr 1
  conv_lhs =>
    rhs
    rw [← show (∫⁻ _ : z.Ω × (ℕ → R.Vec), ENNReal.ofReal c ∂R.experiment z) =
      ENNReal.ofReal c by simp]
  rw [← lintegral_add_right _ measurable_const]
  refine lintegral_congr_ae (hπ.mono fun ω hw => ?_)
  dsimp only
  rw [R.fixedTest_eq _ (hw t).1,R.fixedTest_eq _ (hw t).1,ENNReal.ofReal_add H.2.1
    (H.nonneg (hw t).1),add_comm]

include hh ha

theorem present_lower (t : ℕ) :
    (t : ℝ≥0∞) * ENNReal.ofReal c ≤ R.present h 1 s π t (R.fixedTest a V) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (add_le_add_left ih _).trans ?_
    rw [H.plus hπ,R.present_next (H.test ha) hh zero_le_one (R.fixed_follows hπ)]
    refine add_le_add_right (lintegral_mono_ae ?_) _
    filter_upwards [hπ] with ω hw
    simp only [one_pow,one_mul]
    exact ENNReal.ofReal_le_ofReal (H.stage.test_le ha (hw t).1 (hw t).2)

theorem plan_lower {K : ℝ} (hk : ∀ s ∈ R.fixedSet L a, V s ≤ K) (t : ℕ) :
    (t:ℝ≥0∞)*ENNReal.ofReal c ≤ R.planTotal h s π t + ENNReal.ofReal K := by
  refine (H.present_lower hh ha hπ t).trans ?_
  simp only [present,partialCost,planTotal,one_pow,one_mul]
  refine add_le_add_right ((lintegral_mono_ae (g := fun _ => ENNReal.ofReal K)
    (hπ.mono fun ω hw => ENNReal.ofReal_le_ofReal ?_)).trans (by simp)) _
  rw [R.fixedTest_eq _ (hw t).1]
  exact hk _ (hw t).1

theorem lower : ENNReal.ofReal c ≤ lowerAverage (R.planTotal h s π) := by
  obtain ⟨K,_,hk⟩ := H.2.2.2.1
  exact (constant_total (ENNReal.ofReal c)).liminf_eq.ge.trans
    (shift_averages (k := 0) (N := R.planTotal h s π) ENNReal.ofReal_ne_top
      (Eventually.of_forall (H.plan_lower hh ha hπ (K := K) (fun x hx => (hk x hx).1.2)))).2

theorem present_upper {f : R.State L → R.Vec} (hf : R.FixedSelector h a c V f)
    (hu : R.Uses s π (fun x => (f x,a))) (t : ℕ) :
    R.present h 1 s π t (R.fixedTest a V) =
      (t:ℝ≥0∞)*ENNReal.ofReal c + ENNReal.ofReal (R.fixedTest a V s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_right_comm,← ih,H.plus hπ]
    symm
    refine R.present_eq (H.test ha) hh zero_le_one (R.fixed_follows hπ) _ ?_
    filter_upwards [hπ,hu] with ω hw he
    obtain ⟨hv,heq⟩ := hf.2 _ (hw t).1
    rw [R.fixedTest_eq _ (hw t).1,he t,R.fixed_dp _ _ _ ha (hw t).1 hv,R.dp_one]
    exact heq

theorem average (hs : s ∈ R.fixedSet L a) {f : R.State L → R.Vec}
    (hf : R.FixedSelector h a c V f) (hu : R.Uses s π (fun x => (f x,a))) :
    Tendsto (fun t : ℕ => R.planTotal h s π t / (t:ℝ≥0∞)) atTop (𝓝 (ENNReal.ofReal c)) := by
  obtain ⟨K,_,hk⟩ := H.2.2.2.1
  refine average_squeeze (B := ENNReal.ofReal K) ENNReal.ofReal_ne_top
    (H.plan_lower hh ha hπ (fun x hx => (hk x hx).1.2)) (fun t => ?_)
  have hl : R.planTotal h s π t ≤ R.present h 1 s π t (R.fixedTest a V) := by
    simp only [present,partialCost,planTotal,one_pow,one_mul]
    exact le_add_right le_rfl
  rw [H.present_upper hh ha hπ hf hu,R.fixedTest_eq _ hs] at hl
  exact hl.trans (add_le_add_right (ENNReal.ofReal_le_ofReal (hk s hs).1.2) _)

end FixedValue
end OWMR.Retail
