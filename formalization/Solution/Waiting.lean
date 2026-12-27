module

public import Solution.Growth

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a : ℝ} {D : ℕ → R.Vec} {u : ℕ → R.Pair L}

theorem cum_le (hD : ∀ t, D t ∈ R.box) (t : ℕ) (i : Fin R.n) :
    R.cumulative D t i ≤ t * R.A i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [R.cum_step,Pi.add_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih ((hD t).2 i)

def waitSlope (h : ℝ) := ∑ i, (R.P i + h) * R.A i

theorem waitSlope_nonneg (hh : h ∈ R.rates) : 0 ≤ R.waitSlope h :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (add_nonneg (R.positive i).2.2.le hh.1.le) (R.positive i).1.le

theorem wait_cost (hh : h ∈ R.rates) (hD : ∀ t, D t ∈ R.box)
    (x : R.Vec) {b c : ℝ} (hb : c ≤ b) (t : ℕ) :
    R.allocationCost h b (x + R.cumulative D t) ≤ R.allocationCost h c x + R.waitSlope h * t := by
  have hp (i : Fin R.n) :
      R.phi h i ((x + R.cumulative D t) i) ≤
        R.phi h i (x i) + (R.P i + h) * R.A i * t := by
    refine (R.phi_inc_bound i h (x i) (R.cum_nonneg hD t i)).trans ?_
    rw [mul_assoc,mul_comm (R.A i)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (R.cum_le hD t i)
      (add_nonneg (R.positive i).2.2.le hh.1.le)) _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at hs
  unfold allocationCost waitSlope
  linarith [mul_le_mul_of_nonneg_left hb hh.1.le]

variable {R}

theorem FitPath.wait_r (hf : R.FitPath a h D u) {τ : ℕ}
    (he : ∀ t, τ ≤ t ↔ 0 ≤ (u t).1.1 ∧ (u t).2.2 = a) {t : ℕ} (ht : t ≤ τ+(L:ℕ)) :
    (u t).1.1 = (u 0).1.1 + R.cumulative D t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.lt_of_succ_le ht
    rw [hf.step]
    simp only [nextState,hf.before he h,ih h.le,R.cum_step,add_assoc]

def waitBase (R : Retail) (h a : ℝ) (s : R.State L) :=
  R.allocationCost h (min (R.back s) a) s.1

theorem FitPath.bound (hf : R.FitPath a h D u) (hh : h ∈ R.rates) (ha : a ≤ R.edge L)
    (hs : R.PhysicalState (u 0).1) {τ : ℕ}
    (he : ∀ t, τ ≤ t ↔ 0 ≤ (u t).1.1 ∧ (u t).2.2 = a)
    {C : ℝ} (hC : ∀ b ∈ R.base_interval (u 0).1 a, ‖R.m h b‖ ≤ C) (t : ℕ) :
    R.cost h (u t).1 (u t).2 ≤ max C
      (R.waitBase h a (u 0).1 + R.waitSlope h * ((τ:ℝ)+(L:ℕ))) := by
  have hm := R.front_base_mem hf.step hf.purchase hf.box hs t
  unfold cost
  rcases lt_or_ge t (τ+(L:ℕ)) with ht|ht
  · rw [hf.before he ht,hf.wait_r he ht.le]
    refine le_trans (R.wait_cost hh hf.box (u 0).1.1 hm.1 t) (le_max_of_le_right ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast ht.le)
      (R.waitSlope_nonneg hh)) _
  · rw [(hf.after hh ha he ht).2.2.2.2]
    exact le_max_of_le_left ((le_abs_self _).trans (hC _ hm))

end OWMR.Retail
