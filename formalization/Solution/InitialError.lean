module

public import Solution.Variation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {h a c K B ε : ℝ} {V W : R.State L → ℝ}
  {v D : R.Vec}

def missed (B ε : ℝ) (D : R.Vec) := if (∑ i, D i) < -ε then B else 0

theorem missed_int (B ε : ℝ) : Integrable (R.missed B ε) R.day := by
  have hm : Measurable (R.missed B ε) := Measurable.ite
    (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable ‖B‖
  exact Eventually.of_forall fun _ => by unfold missed; split <;> simp

theorem missed_zero (B : ℝ) :
    Tendsto (fun ε => ∫ D, R.missed B ε D ∂R.day) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_integral_filter_of_dominated_convergence
    (F := R.missed B) (f := fun _ => (0:ℝ)) (l := 𝓝 0) (μ := R.day) (fun _ => ‖B‖)
    (Eventually.of_forall fun ε => (R.missed_int B ε).aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun D => by unfold missed; split <;> simp)
    (integrable_const _) (R.total_positive_ae.mono fun D hd =>
      tendsto_const_nhds.congr' ((eventually_gt_nhds (neg_neg_of_pos hd)).mono fun ε he =>
        (ite_eq_right (not_lt.mpr (by linarith : -ε ≤ ∑ i, D i))).symm)))

def LocalSlope (B : ℝ) (V : R.State L → ℝ) : Prop :=
  ∀ s t, R.Reduced s → R.Reduced t → ‖s‖ ≤ R.LA L + R.total + 1 →
    ‖t‖ ≤ R.LA L + R.total + 1 → |V s - V t| ≤ B * ‖s-t‖

theorem variation_first (ha : a ∈ Ioo (-R.LA L) 0) (hK : 0 ≤ K) (hk : R.UniformBound a K W)
    (hB : 0 ≤ B) (hl : R.LocalSlope B V) (hs : s ∈ R.fixedSet L a)
    (hv : R.Allowed s (v,a)) (hc : ∀ i, v i ≤ R.LA L)
    (hp : a+ε ≤ R.back s) (hu : a+ε ≤ 0) (he : |ε| ≤ 1)
    (hd : D ∈ R.box) (hm : R.nextState s (v,a) D ∈ R.maximalGap a V W) :
    (V (R.nextState s (v,a+ε) D) - V (R.nextState s (v,a) D))/|ε| ≤
      R.variation a K W 1 ε (R.nextState s (v,a) D) + R.missed (B+K) ε D := by
  let x := R.nextState s (v,a) D
  have hn : ‖x‖ ≤ R.LA L + R.total := R.fixed_next_norm ha hs hv hc hd
  have hy : R.Reduced (R.slide 1 ε x) := by
    rw [show x = _ from rfl,R.slide_first]; exact R.next_reduced hs.1 (hv.change_p hp) hd
  have hz := R.slide_norm x 1 ε
  rw [← R.slide_first]
  unfold missed
  split
  next hd' =>
    have h₁ := (norm_le_norm_add_norm_sub' (R.slide 1 ε x) x).trans
      (add_le_add hn (hz.trans he))
    have h₂ := (le_abs_self _).trans ((hl _ x hy hm.1.1 h₁
      (hn.trans (le_add_of_nonneg_right zero_le_one))).trans (mul_le_mul_of_nonneg_left hz hB))
    have hl' : (V (R.slide 1 ε x) - V x) / |ε| ≤ B := by
      rcases eq_or_ne ε 0 with rfl|he'
      · simpa using hB
      exact (div_le_iff₀ (abs_pos.mpr he')).mpr h₂
    exact hl'.trans (by linarith [(abs_le.mp (R.variation_bound hK hk 1 ε x)).1])
  next hd' =>
    have hx := R.slide_start hs hv hp hu hd (not_lt.mp hd')
    rw [variation,ite_eq_left ⟨hm.1,hx⟩,add_zero]
    exact div_le_div_of_nonneg_right (by linarith [hm.2 _ hx]) (abs_nonneg _)

end OWMR.Retail
