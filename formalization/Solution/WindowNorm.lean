module

public import Solution.SignedBound

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h : ℝ} {B : Type} [MeasurableSpace B]

theorem day_marginal {Q : Measure (R.Tape B)} (hf : R.Fresh Q) (t : ℕ) :
    MeasurePreserving (fun u => (u t).2) Q R.day := by
  have := hf.1
  have hm := measurePreserving_snd.comp (R.fresh_day hf t)
  exact hm

theorem fresh_ae {Q : Measure (R.Tape B)} (hf : R.Fresh Q) :
    ∀ᵐ u ∂Q, ∀ t, (u t).2 ∈ R.box :=
  ae_all_iff.mpr fun t => (R.day_marginal hf t).quasiMeasurePreserving.ae R.day_ae

def windowConst (L : ℕ+) (h : ℝ) :=
  max (R.totalEnd + (L:ℕ) * R.total + R.total) (min h R.Pmin)⁻¹

theorem windowConst_pos (L : ℕ+) (hh : h ∈ R.rates) : 0 < R.windowConst L h :=
  (inv_pos.mpr (lt_min hh.1 R.Pmin_pos)).trans_le (le_max_right _ _)

theorem window_norm (hh : h ∈ R.rates) {x : ℕ → R.Pair L} {D : ℕ → R.Vec}
    (hd : ∀ t, D t ∈ R.box) (hf : ∀ t, R.PhysicalState (x t).1 ∧ R.Free (x t).1 (x t).2)
    (hs : ∀ t, (x (t+1)).1 = R.nextState (x t).1 (x t).2 (D t)) (t : ℕ) :
    let c := fun i => R.cost h (x i).1 (x i).2
    ‖x (t+1)‖ ≤ R.windowConst L h * (1 + c t + c (t+1) + c (t+1+(L:ℕ))) := by
  let c := fun i => R.cost h (x i).1 (x i).2
  let B := fun j => R.totalEnd + (min h R.Pmin)⁻¹ * c j
  have hb (j : ℕ) : |R.front (x j).1| ≤ B j ∧ ∀ i, |(x j).2.1 i| ≤ B j :=
    R.signed_controls (q := x j) hh (hf j).2
  have hp (j : ℕ) : |(x j).2.2| ≤ B (j+(L:ℕ)) + (L:ℕ) * R.total := by
    have hx := R.X_mem (L:ℕ) (w := fun i => D (j+i.val)) (fun i => hd _)
    have h := (hb (j+(L:ℕ))).1
    rw [R.front_shift hs] at h
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,hx.2],
      by linarith [(abs_le.mp h).2,hx.1,hx.2]⟩
  have hr (i : Fin R.n) : |(x (t+1)).1.1 i| ≤ B t + R.total := by
    rw [hs]
    exact (abs_add_le _ _).trans (add_le_add ((hb t).2 i)
      ((abs_of_nonneg ((hd t).1 i)).le.trans
        ((R.coord_le_sum (hd t).1 i).trans (R.sum_le_total (hd t)))))
  have hc (j) : 0 ≤ c j := R.cost_nonneg hh (hf j).2
  let K := R.windowConst L h
  have hK : R.totalEnd + (L:ℕ) * R.total + R.total ≤ K := le_max_left _ _
  have hl : (min h R.Pmin)⁻¹ ≤ K := le_max_right _ _
  have hB (j) : B j + (L:ℕ)*R.total + R.total ≤ K + K * c j := by
    unfold B
    linarith [mul_le_mul_of_nonneg_right hl (hc j)]
  have hn (j) := mul_nonneg (R.windowConst_pos L hh).le (hc j)
  have hLa := mul_nonneg (Nat.cast_nonneg (L:ℕ) (α := ℝ)) R.total_pos.le
  change ‖x (t+1)‖ ≤ K * (1 + c t + c (t+1) + c (t+1+(L:ℕ)))
  simp only [mul_add,mul_one]
  change ∀ j, 0 ≤ K * c j at hn
  refine R.pair_bound (hf _).1 (hf _).2 (fun i => (hr i).trans ?_)
    ((hb _).1.trans ?_) (fun i => ((hb _).2 i).trans ?_) ((hp _).trans ?_)
  all_goals linarith [R.total_pos,hB t,hB (t+1),hB (t+1+(L:ℕ)),hn t,hn (t+1),hn (t+1+(L:ℕ))]

end OWMR.Retail
