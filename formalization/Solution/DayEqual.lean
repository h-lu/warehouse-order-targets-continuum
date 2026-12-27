module

public import Solution.BoundarySplit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action}
  {h : ℝ} {X : Set (R.State L)} {V W : R.State L → ℝ}

/-- Equality of continuous tests transfers from almost everywhere to all support points. -/
theorem on_support {E G : Type} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace G] [T2Space G] {μ : Measure E} {S : Set E} {f g : E → G}
    (hs : IsClosed S) (he : μ.support = S) (hm : ∀ᵐ x ∂μ, x ∈ S)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (ha : f =ᵐ[μ] g) : EqOn f g S := by
  have h := Measure.support_subset_of_isClosed (hs.isClosed_eq hf hg)
    (show ∀ᵐ x ∂μ, x ∈ S ∧ f x = g x from hm.and ha)
  rw [he] at h
  exact fun _ hx => (h hx).2

theorem day_zero {f : R.Vec → ℝ} (hf : ContinuousOn f R.box)
    (hn : ∀ D ∈ R.box, 0 ≤ f D) (he : (∫ D, f D ∂R.day) = 0) : ∀ D ∈ R.box, f D = 0 := by
  have ha : f =ᵐ[R.day] 0 := (integral_eq_zero_iff_of_nonneg_ae (R.day_ae.mono hn)
    (R.integrable_on_day hf)).mp he
  exact fun _ hd => on_support isClosed_Icc R.day_support R.day_ae hf continuousOn_const ha hd

theorem day_difference {f g : R.Vec → ℝ} (hf : ContinuousOn f R.box)
    (hg : ContinuousOn g R.box) (hn : ∀ D ∈ R.box, f D ≤ g D) :
    (∫ D, f D ∂R.day) ≤ ∫ D, g D ∂R.day ∧
    ((∫ D, g D ∂R.day) ≤ ∫ D, f D ∂R.day → ∀ D ∈ R.box, f D = g D) := by
  have hi := R.integrable_on_day hf
  have hj := R.integrable_on_day hg
  have ht := integral_mono_ae hi hj (R.day_ae.mono hn)
  refine ⟨ht,fun he D hd => (sub_eq_zero.mp (R.day_zero (hg.sub hf)
    (fun _ hD => sub_nonneg.mpr (hn _ hD)) ?_ D hd)).symm⟩
  rw [integral_sub' hj hi,sub_eq_zero]
  exact le_antisymm he ht

theorem continuous_after (hv : ContinuousOn V X) (hx : ∀ D ∈ R.box, R.nextState s a D ∈ X) :
    ContinuousOn (fun D => V (R.nextState s a D)) R.box :=
  hv.comp' (R.cont_nextState.comp (continuous_const (y := (s,a)) |>.prodMk continuous_id)).continuousOn
    (fun _ hd => hx _ hd)

theorem objective_difference (h : ℝ) (hv : ContinuousOn V X) (hw : ContinuousOn W X)
    (hx : ∀ D ∈ R.box, R.nextState s a D ∈ X) {k : ℝ}
    (hk : ∀ y ∈ X, V y - W y ≤ k) :
    R.objective h V s a - R.objective h W s a ≤ k ∧
      (k ≤ R.objective h V s a - R.objective h W s a →
        ∀ D ∈ R.box, V (R.nextState s a D) - W (R.nextState s a D) = k) := by
  have h₁ := R.continuous_after hv hx
  have h₂ := R.continuous_after hw hx
  have he := R.day_difference (h₁.sub h₂) (continuousOn_const (c := k)) (fun D hd => hk _ (hx D hd))
  simp only [integral_const,probReal_univ,one_smul,integral_sub' (R.integrable_on_day h₁)
    (R.integrable_on_day h₂)] at he
  rw [objective,objective,add_sub_add_left_eq_sub]
  exact he

end OWMR.Retail
