module

public import Solution.MidTerminal

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

  {c B : ℝ} {N : ℕ} {S : Finset ℕ}

theorem DeferBounds.saving (G : R.DeferBounds h κ γ c B C) (P : R.Prepared h C)
    (hq : R.Coupled Q) (hf : R.Reference C Q)
    (hg : ∀ᵐ u ∂Q, ∀ t, (u t).1.2.1 ∈ C.bandSet ∧ (u t).1.2.2 = C.f (u t).1.2.1)
    {x y : R.State L} (hi : ∀ᵐ u ∂Q, (u 0).1.1.1 = x ∧ (u 0).1.2.1 = y) (t : ℕ) :
    h * γ * (∫ u, R.discrepancy κ u t ∂Q) ≤
      (C.V x + C.V y)/2 - C.V ((1/2:ℝ) • (x+y)) := by
  have := hq.1.1
  let N := t+(L:ℕ)+2
  have hs : ∀ j ∈ ({t} : Finset ℕ), j+(L:ℕ)+2 ≤ N := by simp [N]
  have h₁ := hq.first
  have h₂ := hq.second
  have hb₁ : ∀ᵐ u ∂Q, ∀ j, ‖(R.one u j).1.1‖ ≤ C.radius :=
    hf.mono fun _ he j => P.norm (he j).1.1
  have hb₂ : ∀ᵐ u ∂Q, ∀ j, ‖(R.twoPlans u j).1.1‖ ≤ C.radius :=
    hg.mono fun _ he j => P.norm (he j).1.1
  have he₁ := h₁.equal P (hf.mono fun _ he j => (he j).2) hb₁ N
  have he₂ := h₂.equal P (hg.mono fun _ he j => (he j).2) hb₂ N
  have hx : ∀ᵐ u ∂Q, (R.one u 0).1.1 = x := hi.mono fun _ he => he.1
  have hy : ∀ᵐ u ∂Q, (R.twoPlans u 0).1.1 = y := hi.mono fun _ he => he.2
  rw [(init_mean C.V hx).2] at he₁
  rw [(init_mean C.V hy).2] at he₂
  have hm : ∀ᵐ u ∂Q, (R.deferred κ γ {t} u 0).1.1 = (1/2:ℝ) • (x+y) := by
    filter_upwards [hi] with u hu
    refine Eq.trans (R.altered_init (R.midPair u) _ _) ?_
    change (1/2:ℝ) • ((u 0).1.1.1 + (u 0).1.2.1) = _
    rw [hu.1,hu.2]
  obtain ⟨hc,hu⟩ := G.expect P.rate hq hf hs (h₁.path_int P N hb₁) (h₂.path_int P N hb₂)
  rw [Finset.sum_singleton] at hu
  obtain ⟨hv,hw⟩ := G.terminal P hq hs (h₁.value_int P (hb₁.mono fun _ hn => hn N))
    (h₂.value_int P (hb₂.mono fun _ hn => hn N))
  have hl := (G.run hq {t}).compare P hc (init_mean C.V hm).1 hv
  rw [(init_mean C.V hm).2] at hl
  simp only [one,twoPlans] at he₁ he₂ hu
  linarith only [he₁,he₂,hu,hw,hl]

end OWMR.Retail
