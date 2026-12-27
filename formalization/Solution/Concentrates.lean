module

public import Solution.RatioIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {ν : (L : ℕ) → Measure (Fin L → R.Vec)}
  {f g : (L : ℕ) → (Fin L → R.Vec) → ℝ} {a b : ℝ}

theorem vanish_mono {X : ℕ → Type} [∀ L, MeasurableSpace (X L)]
    {μ : (L : ℕ) → Measure (X L)} {s t : (L : ℕ) → Set (X L)}
    (ht : Tendsto (fun L => μ L (t L)) atTop (𝓝 0))
    (h : ∀ L, ∀ᵐ x ∂μ L, x ∈ s L → x ∈ t L) :
    Tendsto (fun L => μ L (s L)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun L => measure_mono_ae (h L))

theorem vanish_union {X : ℕ → Type} [∀ L, MeasurableSpace (X L)]
    {μ : (L : ℕ) → Measure (X L)} {s t : (L : ℕ) → Set (X L)}
    (hs : Tendsto (fun L => μ L (s L)) atTop (𝓝 0))
    (ht : Tendsto (fun L => μ L (t L)) atTop (𝓝 0)) :
    Tendsto (fun L => μ L (s L ∪ t L)) atTop (𝓝 0) := by
  have h := hs.add ht
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun L => measure_union_le _ _)

theorem Concentrates.add (hf : R.Concentrates ν f a) (hg : R.Concentrates ν g b) :
    R.Concentrates ν (fun L x => f L x + g L x) (a+b) := by
  intro ε he
  refine vanish_mono (vanish_union (hf _ (half_pos he)) (hg _ (half_pos he)))
    (fun L => Eventually.of_forall fun x hx => ?_)
  by_contra hn
  have hh : |f L x - a| < ε/2 ∧ |g L x - b| < ε/2 := by
    simpa [Set.mem_union] using hn
  change ε ≤ |f L x + g L x - (a+b)| at hx
  rw [add_sub_add_comm] at hx
  linarith [hh.1,hh.2,abs_add_le (f L x-a) (g L x-b)]

theorem Concentrates.map (hf : R.Concentrates ν f a) {u : ℝ → ℝ} (hu : ContinuousAt u a) :
    R.Concentrates ν (fun L x => u (f L x)) (u a) := by
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hu ε he
  refine vanish_mono (hf δ hδ) (fun L => Eventually.of_forall fun x hx => ?_)
  change δ ≤ |f L x - a|
  change ε ≤ |u (f L x) - u a| at hx
  rw [← Real.dist_eq] at hx ⊢
  exact le_of_not_gt fun hh => hx.not_gt (h hh)

theorem Concentrates.congr_good (hf : R.Concentrates ν f a)
    {s : (L : ℕ) → Set (Fin L → R.Vec)}
    (hs : Tendsto (fun L => ν L (s L)ᶜ) atTop (𝓝 0))
    (h : ∀ L, ∀ x ∈ s L, f L x = g L x) : R.Concentrates ν g a := by
  intro ε he
  refine vanish_mono (vanish_union (hf ε he) hs) (fun L => Eventually.of_forall fun x hx => ?_)
  by_cases hx' : x ∈ s L
  · exact Or.inl (by simpa only [mem_ofPred_eq,h L x hx'] using hx)
  · exact Or.inr hx'

theorem concentrates_sum {I : Type} {u : I → (L : ℕ) → (Fin L → R.Vec) → ℝ}
    {v : I → ℝ} (h : ∀ i, R.Concentrates ν (u i) (v i)) (s : Finset I) :
    R.Concentrates ν (fun L x => ∑ i ∈ s, u i L x) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    simp [not_le.mpr he]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

end OWMR.Retail
