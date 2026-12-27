module

public import Solution.FirstVariation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {h a c K B ε : ℝ} {V W : R.State L → ℝ}
  {Q : Measure (R.Process L)}

namespace FixedProcess
variable (HQ : R.FixedProcess h a c W s Q) (H : R.FixedValue h a c W) (G : R.Constructed h c V)
include HQ H

theorem advance (ha : a ≤ 0) (hK : 0 ≤ K) (hk : R.UniformBound a K W)
    {t : ℕ} (ht : 0 < t) (hl : t < (L:ℕ)) (ε : ℝ) :
    (∫ x, R.variation a K W t ε x ∂(R.marginal Q t).fst) ≤
      ∫ x, R.variation a K W (t+1) ε x ∂(R.marginal Q (t+1)).fst := by
  have := HQ.1.1.1
  have hi j : Integrable (R.variation a K W j ε) (R.marginal Q j).fst :=
    R.variation_int measurable_id H.cont hK hk _ _
  obtain ⟨hn,hen⟩ := HQ.1.integral_step t (hi _)
  obtain ⟨hp,hep⟩ := R.fst_law_integral (hi t)
  rw [← hep,← hen]
  refine marginal_ineq hp hn ?_
  filter_upwards [HQ.2] with u hu
  obtain ⟨hx,he,hv⟩ := hu.2 t
  have hb : (u t).1.2 = ((u t).1.2.1,a) := Prod.ext rfl he
  rw [hb]
  exact H.variation_le ha hK hk ht hl hx hv ε

include G

theorem receipt (ha : a ∈ Ioo (-R.LA L) 0) (hK : 0 ≤ K) (hk : R.UniformBound a K W)
    (hs : s ∈ R.maximalGap a V W) (hb : a < R.back s) :
    ∃ B : ℝ, ∀ᶠ ε in 𝓝 0, -(∫ D, R.missed B ε D ∂R.day) ≤
      ∫ x, R.variation a K W L ε x ∂(R.marginal Q L).fst := by
  have := HQ.1.1.1
  obtain ⟨B,hB,hb'⟩ := G.2.2.2.2 (R.LA L + R.total + 1)
  refine ⟨B+K,?_⟩
  filter_upwards [eventually_lt_nhds (sub_pos.mpr hb),eventually_lt_nhds (neg_pos.mpr ha.2),
    eventually_lt_nhds (show (0:ℝ) < 1 by norm_num),
    eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)] with ε hp hu h₁ h₂
  let d := -(∫ D, R.missed (B+K) ε D ∂R.day)
  have hstep (j : ℕ) (hj : 1 ≤ j) (hl : j ≤ (L:ℕ)) :
      d ≤ ∫ x, R.variation a K W j ε x ∂(R.marginal Q j).fst := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hi : Integrable (R.variation a K W 1 ε) (R.marginal Q (0+1)).fst :=
        R.variation_int measurable_id H.cont hK hk _ _
      obtain ⟨hn,hen⟩ := HQ.1.integral_step 0 hi
      rw [← hen,← show (∫ _ : R.Pair L, d ∂R.marginal Q 0) = d by simp]
      refine marginal_ineq (integrable_const _) hn ?_
      filter_upwards [HQ.2] with u hm
      have hv := (hm.2 0).2.2
      rw [hm.1] at hv
      have he : (u 0).1.2 = ((u 0).1.2.1,a) := Prod.ext rfl (hm.2 0).2.1
      rw [he,hm.1]
      exact H.start_le G ha hK hk hB hb' hs hv (by linarith) (by linarith)
        (abs_le.mpr ⟨h₂.le,h₁.le⟩)
    | succ j hj ih =>
      exact (ih (by omega)).trans (HQ.advance H ha.2.le hK hk hj hl ε)
  exact hstep _ L.pos le_rfl

end FixedProcess
end OWMR.Retail
