module

public import Solution.SkipMean

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h κ : ℝ} {C : R.Control L} {W : R.WordData C}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {t k j : ℕ} {P : Finset ℝ}
  {μ ν : Measure (R.Pair L)}

theorem list_lower (H : R.Ready h C) (hu : R.UniqueLaw h C μ)
    (A : R.Varying W) (hd : R.ClosedDensities) :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, 1 ≤ J → ∀ (ν : Measure (R.Pair L)) P, R.FiniteLaw ν →
      R.UsesP ν P → P.card ≤ J →
      ENNReal.ofReal (C.c + c / (J : ℝ)^2) ≤ R.lawCost h ν := by
  obtain ⟨a,ha,hm⟩ := R.mass_proof hd _ _ _ _ H hu W A
  obtain ⟨b,hb,hb'⟩ := distance_proof W.a W.b A.strict
  obtain ⟨K,hK,hskip⟩ := R.skip_proof _ _ _ _ H hu W A
  obtain ⟨_,B,_,hB,_,_,hmid⟩ := R.midpoint_proof hd _ _ _ H W.trigger A.trigger_pos
  let M := K*((W.k:ℝ)+1)*B
  have hM : 0 < M := by unfold M; positivity
  refine ⟨a*b^2/M,by positivity,fun J hJ ν P hv hp hc => ?_⟩
  have hn := (R.averageOrder_proof L ν hv).2.2.2 P hp
  obtain ⟨hf,hf',hl⟩ := hb' J hJ P hn hc
  obtain ⟨Q,hq⟩ := R.coupling_proof L μ ν hu.1.1.1 hv.1
  obtain ⟨D,hD,he⟩ := hv.excess H
  have ht : R.Test C (distanceTo P) := ⟨hf.continuousOn,fun x _ => (hf' x).1⟩
  have hs := hskip ν P Q hv hp hq
  have hr : R.Reference C Q := ae_of_ae_map R.measurable_one.aemeasurable
    (H.stationary_on hu.1 hq.2.1)
  let z (i) := ∫ u, R.discrepancy W.trigger u i ∂Q
  have h₁ (t) (hj : C.m+W.k ≤ t) : a * (b/(J:ℝ))^2 ≤
      K * ∑ i ∈ Finset.Icc (t-W.k) t, z i := by
    obtain ⟨hi,hg⟩ := hm _ hq.2.1 _ ht _ hj
    have h₂ : a * (b/(J:ℝ))^2 ≤ a * (∫ x in W.interval, distanceTo P x)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) ha.le
    exact h₂.trans (hg.trans (skip_mean hq.1 hi hK (hs.mono fun _ hw => hw t hj)))
  have h₂ := lookback_limit (Nat.le_add_left W.k C.m) (hq.1.disc_mean W.trigger) hK h₁
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (hmid _ _ _ hq hr hu.1.1 hv D hD he)
    (by positivity))
  rw [he]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  rw [div_right_comm,div_le_iff₀ hM]
  rw [div_pow,← mul_div_assoc,← mul_assoc] at h₃
  exact h₃.trans_eq (mul_comm M D)

theorem dynamicLower_proof (R : Retail) : R.dynamicLowerGoal := by
  intro hd L h C μ H hu W A
  obtain ⟨c,hc,hb⟩ := list_lower H hu A hd
  refine ⟨c,hc,fun J hJ => ⟨hb J hJ,fun ξ hξ => ?_⟩⟩
  obtain ⟨_,ν,P,hν,hl,hP,hp,_⟩ := R.listOccupation_proof L h H.prep.rate J hJ ξ hξ
  have hg := (hb J hJ ν P hν hp hP).trans hl
  exact ⟨hg,fun _ hS _ _ hπ => hg.trans ((R.gJ_le_value hS).trans (R.value_le_N hπ h))⟩

end OWMR.Retail

namespace OWMR.Tasks

theorem lower_proof (R : Retail) : lower R :=
  ⟨R.coupling_proof,R.curvature_proof,R.deferral_proof,R.midpoint_proof,R.energy_proof,
    R.interpolation_proof,R.mass_proof,R.component_proof,R.averageOrder_proof,
    Retail.distance_proof,R.skip_proof,R.dynamicLower_proof⟩

end OWMR.Tasks
