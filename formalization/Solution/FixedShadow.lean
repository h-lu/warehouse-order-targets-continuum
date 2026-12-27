module

public import Solution.FixedClip

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {a h β : ℝ}
    {D : ℕ → R.Vec} {x y : ℕ → R.Pair L}

theorem Adjusted.fixed (H : R.Adjusted D x y) (ha : a ≤ 0) (hs : (y 0).1 ∈ R.fixedSet L a)
    (hp : ∀ j, (x j).2.2 = a) (n : ℕ) :
    (y n).1 ∈ R.fixedSet L a ∧ R.FixedChoice a (y n).1 (y n).2 := by
  have he (n : ℕ) (hs : (y n).1 ∈ R.fixedSet L a) : (y n).2.2 = a := by
    simp only [H.rule,adjust,hp,min_eq_left hs.2.1]
  have hu (n : ℕ) : (y n).1 ∈ R.fixedSet L a := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [H.second,show (y n).2 = ((y n).2.1,a) from Prod.ext rfl (he n ih)]
      exact R.fixed_next ha ih ((H.feasible n).2.change_p ih.2.1) (H.box n)
  exact ⟨hu n,(H.feasible n).2,he n (hu n)⟩

theorem FixedParams.compare (H : R.FixedParams L h a β) (hs : s ∈ R.fixedSet L a)
    (ht : t ∈ R.fixedSet L a) (hs' : ‖s‖ ≤ R.LA L) (ht' : ‖t‖ ≤ R.LA L)
    {K : ℝ} (hK : 0 ≤ K) {τ : trivialSeed.Ω × (ℕ → R.Vec) → ℕ} (hm : Measurable τ)
    (hτ : (∫⁻ ω, ((τ ω + ((L:ℕ)+1):ℕ):ℝ≥0∞) ∂R.experiment trivialSeed) = ENNReal.ofReal K)
    (hd : ∀ᵐ ω ∂R.experiment trivialSeed, ∀ i, R.LA L + R.total + R.LA L ≤ R.cumulative ω.2 (τ ω) i) :
    R.fixedPV h a β t - R.fixedPV h a β s ≤ R.slope R.Hmin * (1 + (R.n:ℝ)) * K * ‖s-t‖ := by
  obtain ⟨π,hπ,he,hc⟩ := H.attain hs trivialSeed
  obtain ⟨ρ,_,hy⟩ := R.adjusted_plan ht.1 (R.fixed_follows hπ)
  have hρ : R.Follows (· ∈ R.fixedSet L a) (R.FixedChoice a) t ρ :=
    (hy.and hπ).mono fun _ hu => hu.1.fixed H.coord.2.le ht (fun j => (hu.2 j).2.2)
  let c := R.slope R.Hmin * (1 + (R.n:ℝ)) * ‖s-t‖
  have h0 : 0 ≤ c := mul_nonneg (mul_nonneg (R.slope_nonneg R.Hmin_rate) (by positivity))
    (norm_nonneg _)
  have hle : R.discounted h β t ρ ≤ R.discounted h β s π + ENNReal.ofReal c *
      (∫⁻ ω, ((τ ω + ((L:ℕ)+1):ℕ):ℝ≥0∞) ∂R.experiment trivialSeed) := by
    unfold discounted
    rw [← lintegral_const_mul _ (by fun_prop),← lintegral_add_right _ (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [hπ,hc,hy,hd] with ω hx hv ha hg
    have h' := ha.agree ht' (H.path_norm hs' hx hv ha.box) hg
    refine weighted_difference H.discount h0 (fun j => ⟨ha.cost H.rate le_rfl j,fun hj => ?_⟩)
    exact congrArg (fun q : R.Pair L => R.cost h q.1 q.2) (h' j (by omega))
  rw [he,hτ,← ENNReal.ofReal_mul h0,← ENNReal.ofReal_add (H.nonneg hs) (mul_nonneg h0 hK)] at hle
  have hu := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (H.nonneg hs) (mul_nonneg h0 hK))).mp
    ((H.lower ht hρ).trans hle)
  unfold c at hu
  linarith

end OWMR.Retail
