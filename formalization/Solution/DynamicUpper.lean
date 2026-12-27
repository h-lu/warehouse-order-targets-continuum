module

public import Solution.UpperConstant

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped Classical

theorem dynamicUpper_proof (R : Retail) : R.dynamicUpperGoal := by
  intro hd L h C H
  obtain ⟨m,hm⟩ := H.negative_drift
  obtain ⟨B,hB,hb⟩ := H.fine_bound hd hm
  obtain ⟨K,hK,hk⟩ := H.common_upper hm hB
  refine ⟨m,B,K,hm,hB,hK,fun J hj => ?_⟩
  obtain ⟨hk₁,hk₂⟩ := hk J hj
  by_cases hf : C.spacing J ≤ C.ρ/(m:ℝ)
  · obtain ⟨b,hg⟩ := hb J hj hf
    obtain ⟨z,π,hπ,he⟩ := H.fine_policy hj hg
    dsimp only
    rw [ite_eq_left hf]
    have hc := (H.levels_card hj).le
    refine ⟨hc,z,π,hπ,fun ξ hξ => ?_⟩
    exact ⟨fun _ => he ξ hξ,fun ha => (ha hf).elim,
      (R.gJ_le_value hc).trans (R.value_le_N (R.safe_admissible hξ hπ) h),
      (he ξ hξ).trans (ENNReal.ofReal_le_ofReal hk₁)⟩
  · obtain ⟨z,π,hπ,_,he⟩ := R.fit_proof L h H.prep.rate (R.edge L) le_rfl
    dsimp only
    rw [ite_eq_right hf]
    have hc : ({R.U h - R.edge L} : Finset ℝ).card ≤ J := by rw [Finset.card_singleton]; omega
    have hs : R.Safe (↑({R.U h - R.edge L} : Finset ℝ) : Set ℝ) π := by simpa using hπ
    refine ⟨hc,z,π,hs,fun ξ hξ => ?_⟩
    have ha := (he ξ hξ).1
    exact ⟨fun hu => (hf hu).elim,fun _ => ha,
      (R.gJ_le_value hc).trans (R.value_le_N (R.safe_admissible hξ hs) h),
      ha.le.trans (ENNReal.ofReal_le_ofReal (hk₂ hf))⟩

end OWMR.Retail
