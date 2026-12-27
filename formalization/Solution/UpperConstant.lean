module

public import Solution.EntryAverage

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {m : ℕ} {B b : ℝ}

theorem Ready.common_upper (H : R.Ready h C) (hm : R.NegativeDrift C m) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ J : ℕ, 2 ≤ J →
      (C.c + B * C.spacing J ^ 2 ≤ C.c + K / (J:ℝ)^2) ∧
      (¬ C.spacing J ≤ C.ρ/(m:ℝ) → R.receipt L h (R.edge L) ≤ C.c + K / (J:ℝ)^2) := by
  let a := C.ρ/(m:ℝ)
  let r := R.receipt L h (R.edge L)
  let q := 2 * (C.pbar + R.LA L)
  let M := B + r/a^2
  have ha : 0 < a := div_pos H.rect.pos (Nat.cast_pos.mpr hm.1)
  have hr : 0 ≤ r := R.receipt_nonneg H.prep.rate _ _
  have hq := mul_pos zero_lt_two (add_pos H.prep.ppos (R.LA_pos L))
  have hM : 0 < M := add_pos_of_pos_of_nonneg hB (by positivity)
  refine ⟨M*q^2,mul_pos hM (sq_pos_of_pos hq),fun J hj => ?_⟩
  have hd := H.spacing_pos hj
  have hu : M * C.spacing J ^ 2 ≤ M*q^2 / (J:ℝ)^2 := by
    rw [mul_div_assoc,← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (H.spacing_bound hj) 2) hM.le
  refine ⟨add_le_add_right ((mul_le_mul_of_nonneg_right (show B ≤ M from
    le_add_of_nonneg_right (by positivity)) (sq_nonneg _)).trans hu) _,fun hf => ?_⟩
  have hl : a < C.spacing J := lt_of_not_ge hf
  calc
    r = (r/a^2)*a^2 := (div_mul_cancel₀ r (pow_ne_zero 2 ha.ne')).symm
    _ ≤ M * C.spacing J^2 := mul_le_mul (le_add_of_nonneg_left hB.le)
      (pow_le_pow_left₀ ha.le hl.le 2) (sq_nonneg _) hM.le
    _ ≤ M*q^2/(J:ℝ)^2 := hu
    _ ≤ C.c + M*q^2/(J:ℝ)^2 := le_add_of_nonneg_left H.prep.eqn.2.1

theorem Ready.fine_policy (H : R.Ready h C) (hj : 2 ≤ J)
    (hb : R.ChargeBound h (C.c + B * C.spacing J^2) b C.bandSet (C.rounded J)) :
    ∃ (z : Seed) (π : R.Policy L z), R.Safe (C.levels h J) π ∧
      ∀ ξ : R.Stock L, R.Valid ξ →
        upperAverage (R.N h ξ π) ≤ ENNReal.ofReal (C.c + B * (C.spacing J)^2) := by
  obtain ⟨z,π,hπ,he⟩ := R.gridEntry_proof L h C H J hj
  refine ⟨z,π,hπ,fun ξ hξ => ?_⟩
  obtain ⟨τ,ht,hi,hf,hp⟩ := he ξ hξ
  refine hb.after (H.grid_adapted hj) H.prep.rate (R.admissible_univ (R.safe_admissible hξ hπ))
    ht hi hf ?_
  filter_upwards [hp] with ω hw
  obtain ⟨_,_,_,_,_,_,_,hs,_,ha⟩ := hw
  exact ⟨hs,ha⟩

end OWMR.Retail
