module

public import Solution.LowBand

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {h : ℝ} {C : R.Control L} {J N T k t : ℕ}
  {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
  {D : ℕ → R.Vec} {x : ℕ → R.Pair L}

namespace LowPath
variable (P : R.LowPath D N x)
include P

theorem upper {j} (hj : j < N+(L:ℕ)+1) :
    (x j).2.1 ≤ (x 0).1.1 + R.cumulative D j := by
  have ha (k : ℕ) (hk : k < N+(L:ℕ)+1) : (x k).2.1 ≤ (x k).1.1 := by
    rcases lt_or_ge k N with h|h
    · rw [P.wait _ h]; exact le_rfl
    · have hr := P.through h hk.le
      rw [P.reset _ h hk hr]
      exact (lowReset_spec ⟨P.valid k,hr.1⟩ hr.2).1.1.2
  induction j with
  | zero => simpa only [R.cum_zero,add_zero] using ha 0 hj
  | succ j ih =>
    refine (ha _ hj).trans ?_
    rw [P.step,R.cum_step,← add_assoc]
    exact add_le_add_left (ih (by omega)) _

theorem estimate (hh : h ∈ R.rates) {j} (hj : j < N+(L:ℕ)+1) :
    R.cost h (x j).1 (x j).2 ≤ R.waitBase h (-R.LA L) (x 0).1 + R.waitSlope h * j := by
  have hb : min (R.back (x 0).1) (-R.LA L) ≤ R.front (x j).1 := by
    refine le_trans ?_ (R.back_le_front (P.valid _))
    rcases le_total j N with ht|ht
    · rw [(P.waiting ht).2]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (R.sum_nonneg (R.cum_nonneg P.box _)))
    · exact (min_le_right _ _).trans (P.through ht hj.le).2
  refine le_trans ?_ (R.wait_cost hh P.box _ hb j)
  rcases lt_or_ge j N with ht|ht
  · rw [cost,P.wait j ht,idleAction,(P.waiting ht.le).1]
  · obtain ⟨_,hn,_⟩ := P.period (Finset.mem_Ico.mpr ⟨ht,hj⟩)
    have hv := P.upper hj
    exact sub_le_sub (add_le_add_right (Finset.sum_le_sum fun i _ =>
      (R.phi_strict i hh).monotoneOn (hn i) ((hn i).trans (hv i)) (hv i)) _) le_rfl

theorem prefix_bound (hh : h ∈ R.rates) (hT : N+(L:ℕ)+1 = T) :
    ∑ j ∈ Finset.range T, ENNReal.ofReal (R.cost h (x j).1 (x j).2) ≤
      ENNReal.ofReal (T * (R.waitBase h (-R.LA L) (x 0).1 + R.waitSlope h * T)) := by
  have h₁ := R.waitSlope_nonneg hh
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine le_trans (Finset.sum_le_sum (s := Finset.range T) (fun j hj => ENNReal.ofReal_le_ofReal
    ((P.estimate hh (j := j) (by rw [hT]; exact Finset.mem_range.mp hj)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ T by
        exact_mod_cast (Finset.mem_range.mp hj).le) h₁) _)))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end LowPath

theorem low_integral {τ : z.Ω × (ℕ → R.Vec) → ℕ} (hh : h ∈ R.rates) (ht : R.EntryDate z τ)
    (hp : ∀ᵐ ω ∂R.experiment z, R.LowPath ω.2 (τ ω) (R.transformed h ξ π ω)) :
    (∫⁻ ω, ∑ j ∈ Finset.range (τ ω + ((L:ℕ)+1)), ENNReal.ofReal
        (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2) ∂R.experiment z) < ⊤ := by
  let B := R.waitBase h (-R.LA L) (R.project h ξ)
  let F := fun ω => ((τ ω:ℝ)+((L:ℕ)+1:ℕ)) * (B + R.waitSlope h * ((τ ω:ℝ)+((L:ℕ)+1:ℕ)))
  have hi : Integrable F (R.experiment z) := ht.1.delay_integrable _ _ _
  refine lt_of_le_of_lt ?_ ((lintegral_ofReal_le_lintegral_eNorm F).trans_lt hi.2)
  apply lintegral_mono_ae
  filter_upwards [hp] with ω hω
  simpa only [Nat.cast_add,F,B,R.shifted_cost,transformed,R.run_zero] using
    hω.prefix_bound hh (T := τ ω+((L:ℕ)+1)) rfl

end OWMR.Retail
