module

public import Solution.Flush

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {N : ℕ} {D : ℕ → R.Vec} {h : ℝ}
  {x : ℕ → R.Pair L} {f : R.State L → R.Action}

namespace WarmPath
variable (H : R.WarmPath f D N x)
include H

theorem upper {j} (hj : j < N+(L:ℕ)+1) :
    (x j).2.1 ≤ (x 0).1.1 + R.cumulative D j := by
  induction j with
  | zero =>
    rcases lt_or_ge 0 N with h|h
    · simp [H.wait 0 h]
    · have hr := H.through h hj.le
      rw [H.reset 0 h hj hr,R.cum_zero,add_zero]
      exact (R.reset_spec ⟨H.valid _,hr.1⟩ hr.2).1.1.2
  | succ j ih =>
    have ht : (x (j+1)).2.1 ≤ (x (j+1)).1.1 := by
      rcases lt_or_ge (j+1) N with h|h
      · rw [H.wait _ h]
      · have hr := H.through h hj.le
        rw [H.reset _ h hj hr]
        exact (R.reset_spec ⟨H.valid _,hr.1⟩ hr.2).1.1.2
    refine ht.trans ?_
    rw [H.step,R.cum_step,← add_assoc]
    exact add_le_add_left (ih (by omega)) _

theorem estimate (hh : h ∈ R.rates) {j} (hj : j < N+(L:ℕ)+1) :
    R.cost h (x j).1 (x j).2 ≤ R.waitBase h 0 (x 0).1 + R.waitSlope h * j := by
  have hb : min (R.back (x 0).1) 0 ≤ R.front (x j).1 := by
    refine le_trans ?_ (R.back_le_front (H.valid _))
    rcases le_total j N with h|h
    · rw [(H.waiting h).2]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (R.sum_nonneg (R.cum_nonneg H.box _)))
    · exact (min_le_right _ _).trans (H.through h hj.le).2
  refine le_trans ?_ (R.wait_cost hh H.box _ hb j)
  rcases lt_or_ge j N with ht|ht
  · rw [cost,H.wait j ht,(H.waiting ht.le).1]
  · obtain ⟨_,hn,_⟩ := H.period (Finset.mem_Ico.mpr ⟨ht,hj⟩)
    have hv := H.upper hj
    exact sub_le_sub (add_le_add_right (Finset.sum_le_sum fun i _ =>
      (R.phi_strict i hh).monotoneOn (hn i) ((hn i).trans (hv i)) (hv i)) _) le_rfl

theorem prefix_bound (hh : h ∈ R.rates) (T : ℕ) (he : N+(L:ℕ)+1 = T) :
    ∑ j ∈ Finset.range T, ENNReal.ofReal (R.cost h (x j).1 (x j).2) ≤
      ENNReal.ofReal (T * (R.waitBase h 0 (x 0).1 + R.waitSlope h * T)) := by
  have h₁ := R.waitSlope_nonneg hh
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine le_trans (Finset.sum_le_sum (s := Finset.range T) (fun j hj => ENNReal.ofReal_le_ofReal
    ((H.estimate hh (j := j) (by rw [he]; exact Finset.mem_range.mp hj)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ T by
        exact_mod_cast (Finset.mem_range.mp hj).le) h₁) _)))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end WarmPath
end OWMR.Retail
