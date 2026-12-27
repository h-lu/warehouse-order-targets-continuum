module

public import Solution.DeferMean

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

theorem Prepared.mid_value (P : R.Prepared h C) (hu : R.JointRun u) (N : ℕ) :
    C.V (R.midPair u N).1 ≤ (C.V (u N).1.1.1 + C.V (u N).1.2.1)/2 := by
  change C.V ((1/2:ℝ) • ((u N).1.1.1 + (u N).1.2.1)) ≤ _
  rw [smul_add]
  refine (P.convex.2 (hu.left.reduced N) (hu.right.reduced N)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).trans ?_
  simp only [smul_eq_mul]
  exact le_of_eq (by ring)

theorem DeferBounds.terminal (G : R.DeferBounds h κ γ c B C) (P : R.Prepared h C)
    (hq : R.Coupled Q) (hs : ∀ t ∈ S, t+(L:ℕ)+2 ≤ N)
    (hi₁ : Integrable (fun u => C.V (u N).1.1.1) Q)
    (hi₂ : Integrable (fun u => C.V (u N).1.2.1) Q) :
    Integrable (fun u => C.V (R.deferred κ γ S u N).1.1) Q ∧
    (∫ u, C.V (R.deferred κ γ S u N).1.1 ∂Q) ≤
      ((∫ u, C.V (u N).1.1.1 ∂Q) + ∫ u, C.V (u N).1.2.1 ∂Q)/2 := by
  have H := G.run hq S
  have he : ∀ᵐ u ∂Q, C.V (R.deferred κ γ S u N).1.1 ≤
      (C.V (u N).1.1.1 + C.V (u N).1.2.1)/2 := by
    filter_upwards [hq.runs] with u hu
    rw [hu.restored κ γ hs]
    exact P.mid_value hu N
  have hav := (hi₁.add hi₂).div_const 2
  have hm := P.eqn.test.meas.comp (H.meas_pair N).fst
  have hi : Integrable (fun u => C.V (R.deferred κ γ S u N).1.1) Q := by
    refine hav.mono' (hm.aestronglyMeasurable.congr
      (H.path.mono fun _ hw => R.patch_eq _ (hw N).2.1)) ?_
    filter_upwards [H.path,he] with u hw hu
    rw [Real.norm_eq_abs,abs_of_nonneg (P.eqn.test.nonneg _ (hw N).2.1)]
    exact hu
  refine ⟨hi,?_⟩
  rw [← integral_add hi₁ hi₂,← integral_div]
  exact integral_mono_ae hi hav he

theorem init_mean {Ω E : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (V : E → ℝ) {x : Ω → E} {s : E} (he : ∀ᵐ ω ∂ν, x ω = s) :
    Integrable (fun ω => V (x ω)) ν ∧ (∫ ω, V (x ω) ∂ν) = V s := by
  have eq := he.mono fun _ h => congrArg V h
  exact ⟨(integrable_const _).congr (EventuallyEq.symm eq),
    (integral_congr_ae eq).trans (by simp)⟩

end OWMR.Retail
