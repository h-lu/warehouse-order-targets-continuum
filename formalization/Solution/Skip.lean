module

public import Solution.SkipGap

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h κ : ℝ} {C : R.Control L} {W : R.WordData C}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {t k j : ℕ} {P : Finset ℝ}
  {μ ν : Measure (R.Pair L)}

theorem Varying.trigger_pos (A : R.Varying W) : 0 < W.trigger :=
  div_pos A.pos (by positivity)

theorem Varying.trigger_le (A : R.Varying W) : W.trigger ≤ W.κ :=
  div_le_self A.pos.le (by linarith [Nat.cast_nonneg (α := ℝ) W.k])

theorem Varying.skip_bound (A : R.Varying W) (H : R.JointRun u) (ht : W.k ≤ t)
    (h₀ : W.κ ≤ R.quantity (u (t-W.k)).1.1) (h₁ : W.κ ≤ R.quantity (u t).1.1)
    (hp : 0 < R.quantity (u t).1.2 → (u t).1.2.2.2 ∈ P) :
    distanceTo P (u t).1.1.2.2 ^ 2 ≤ (1/((min 1 W.trigger)^2)) *
      ∑ j ∈ Finset.Icc (t-W.k) t, R.discrepancy W.trigger u j := by
  let e := min 1 W.trigger
  let z := ∑ j ∈ Finset.Icc (t-W.k) t, R.discrepancy W.trigger u j
  have he : 0 < e := lt_min zero_lt_one A.trigger_pos
  have ha : e^2 ≤ 1 := by simpa using pow_le_pow_left₀ he.le (show e ≤ 1 from min_le_left _ _) 2
  have hh := distanceTo_mem P (u t).1.1.2.2
  have hu : ∀ j, t-W.k ≤ j → j ≤ t → R.discrepancy W.trigger u j ≤ z := fun j h₀' h₁' =>
    Finset.single_le_sum (f := R.discrepancy W.trigger u) (fun l _ => (R.discrepancy_mem _ _ l).1)
      (Finset.mem_Icc.mpr ⟨h₀',h₁'⟩)
  change _ ≤ 1/e^2 * z
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  rcases le_or_gt (e^2) z with hl|hl
  · exact (mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ hh.1 hh.2 2)).trans hl
  have hj : 0 < R.quantity (u t).1.2 := by
    let k := W.k-1
    have hk : k.succ = W.k := Nat.sub_add_cancel A.kpos
    have hd : t-W.k+k+1 = t := by omega
    have hq : 4*((k:ℝ)+1)*W.trigger ≤ R.quantity (u (t-W.k+k+1)).1.1 := by
      rw [hd,← Nat.cast_succ,hk]
      exact (by nlinarith [A.trigger_pos,show 4*((W.k:ℝ)+1)*W.trigger = W.κ from
        mul_div_cancel₀ _ (by positivity)] : 4*(W.k:ℝ)*W.trigger ≤ W.κ).trans h₁
    have hy := H.no_skip A.trigger_pos (A.trigger_le.trans h₀) hq
      (fun j hj => (hu _ (by omega) (by omega)).trans_lt hl)
    rwa [hd] at hy
  refine (mul_le_of_le_one_right (sq_nonneg _) ha).trans (le_trans ?_ (hu t (by omega) le_rfl))
  rw [disc_eq ((A.trigger_le.trans h₁).trans (le_max_left _ _))]
  exact pow_le_pow_left₀ hh.1 (distanceTo_le (hp hj) _) 2

theorem skip_proof (R : Retail) : R.skipGoal := by
  intro L h C μ H hu W A
  have he := A.trigger_pos
  refine ⟨1/((min 1 W.trigger)^2),by positivity,fun ν P Q _ hp hm => ?_⟩
  have hv : ∀ᵐ u ∂Q, ∀ t, (u t).1.2 ∈ ν.support := by
    apply ae_all_iff.mpr
    intro t
    have hs : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
    have ht := hm.1.second.pair t
    rw [hm.2.2.2.1 t] at ht
    exact ht.quasiMeasurePreserving.ae hs
  rw [ae_all_iff]
  intro t
  by_cases ht : C.m+W.k ≤ t
  · have he := ae_of_ae_map R.measurable_one.aemeasurable
      (A.event H hu.1 hm.2.1 ht).2
    filter_upwards [hm.1.runs,hv,he] with u hrun hs he _ hw
    exact A.skip_bound hrun (by omega) (he hw).1 (he hw).2.1 (hp _ (hs t))
  exact Eventually.of_forall fun _ hf => (ht hf).elim

end OWMR.Retail
