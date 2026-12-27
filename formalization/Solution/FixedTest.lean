module

public import Solution.FixedPoint

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a h β : ℝ} {V U : R.State L → ℝ}
  {z : Seed} {π : R.Plan L z} {f : R.State L → R.Vec}

theorem fixed_test (ha : a ≤ 0) (hv : ContinuousOn V (R.fixedSet L a))
    (hn : ∀ s ∈ R.fixedSet L a, 0 ≤ V s) : R.TestValue (R.fixedTest a V) := by
  have hc := R.cont_fixedTest ha hv
  exact ⟨measurable_patch (R.closed_reduced _) hc.lowerSemicontinuousOn,
    fun _ hs => hn _ (R.retract_mem ha hs),fun _ hs _ hu => R.next_integrable hc hs hu⟩

theorem follows_fixed (ha : a ≤ 0) (hs : s ∈ R.fixedSet L a)
    (hf : ∀ s ∈ R.fixedSet L a, R.Allowed s (f s,a))
    (hu : R.Uses s π (fun x => (f x,a))) :
    R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π := by
  filter_upwards [R.experiment_ae z,hu] with ω hd he t
  have hx (n) : (R.path s π ω n).1 ∈ R.fixedSet L a := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [R.path_step,he n]
      exact R.fixed_next ha ih (hf _ ih) (hd _)
  refine ⟨hx t,?_,congrArg Prod.snd (he t)⟩
  rw [he t]
  exact hf _ (hx t)

theorem fixed_follows (hπ : R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π) :
    R.Follows R.Reduced R.Allowed s π := hπ.mono fun _ hw t => ⟨(hw t).1.1,(hw t).2.1⟩

theorem FStep.test_le {R : Retail} {s : R.State L} {b : R.Action} {V U : R.State L → ℝ}
    (H : R.FStep h a β U V) (ha : a ≤ 0) (hs : s ∈ R.fixedSet L a)
    (hb : R.FixedChoice a s b) :
    R.fixedTest a U s ≤ R.dp h β (R.fixedTest a V) s b := by
  rcases b with ⟨v,p⟩
  obtain ⟨hv,rfl⟩ := hb
  rw [R.fixedTest_eq U hs,R.fixed_dp _ _ _ ha hs hv]
  exact H.le _ hs _ hv

theorem fixed_partial_le (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0)
    (hβ : 0 ≤ β) (hπ : R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) s π) (T : ℕ) :
    ENNReal.ofReal (R.fixedIter h a β T s) ≤ R.partialCost h β s π T := by
  let F := R.fixedIter (L := L) h a β
  have hs : s ∈ R.fixedSet L a := (hπ.exists.choose_spec 0).1
  have hl (t n : ℕ) :
      ENNReal.ofReal (F (t+n) s) ≤ R.present h β s π t (R.fixedTest a (F n)) := by
    induction t generalizing n with
    | zero => simp [R.fixedTest_eq _ hs]
    | succ t ih =>
      rw [Nat.succ_add]
      refine (ih (n+1)).trans ?_
      have he := R.fixed_iter_step h β ha n
      have hv := R.fixed_test ha.2.le he.cont (fun _ => R.fixed_iter_nonneg hh ha hβ n)
      rw [R.present_next hv hh hβ (R.fixed_follows hπ)]
      exact add_le_add_right (lintegral_mono_ae (hπ.mono fun ω hw => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (he.test_le ha.2.le (hw t).1 (hw t).2) (pow_nonneg hβ t)))) _
  simpa [present,F,fixedIter,fixedTest] using hl T 0

end OWMR.Retail
