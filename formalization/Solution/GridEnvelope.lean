module

public import Solution.GridEntry

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {m : ℕ} {F : R.State L → (ℕ → R.Vec) → R.Process L}

/-- The accumulated nonnegative shifted charges along a path. -/
def pathCharge (R : Retail) (h : ℝ) (u : R.Process L) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, ENNReal.ofReal (R.cost h (u k).1.1 (u k).1.2)

theorem AdaptedPath.meas_charge (A : R.AdaptedPath F) (h : ℝ) (n : ℕ) :
    Measurable (fun z : R.State L × (ℕ → R.Vec) => R.pathCharge h (F z.1 z.2) n) :=
  Finset.measurable_fun_sum _ fun t _ =>
    ((R.cont_cost h).measurable.comp (A.meas t)).ennreal_ofReal

theorem Ready.real_charge (H : R.Ready h C) (hj : 2 ≤ J) (hs : s ∈ C.bandSet) (n : ℕ) :
    (∫⁻ D, R.pathCharge h (C.rounded J s D) n ∂R.stream) =
    ENNReal.ofReal (∫ D, R.pathSum h (C.rounded J s D) n ∂R.stream) := by
  have hn (D) (hd : R.InBox D) (k : ℕ) :
      0 ≤ R.cost h (C.rounded J s D k).1.1 (C.rounded J s D k).1.2 :=
    R.cost_nonneg H.prep.rate ((H.grid_run hj hs hd).capped k).1
  rw [ofReal_integral_eq_lintegral_ofReal (H.grid_int hj hs n)
    (R.stream_ae.mono fun D hd => Finset.sum_nonneg fun k _ => hn D hd k)]
  exact lintegral_congr_ae (R.stream_ae.mono fun D hd =>
    (ENNReal.ofReal_sum_of_nonneg (fun k _ => hn D hd k)).symm)

def ChargeBound (R : Retail) (h c b : ℝ) (S : Set (R.State L))
    (F : R.State L → (ℕ → R.Vec) → R.Process L) : Prop :=
  ∀ s ∈ S, ∀ n : ℕ, (∫⁻ D, R.pathCharge h (F s D) n ∂R.stream) ≤
    (n:ℝ≥0∞) * ENNReal.ofReal c + ENNReal.ofReal b

theorem Ready.fine_bound (H : R.Ready h C) (hd : R.ClosedDensities)
    (hm : R.NegativeDrift C m) :
    ∃ A : ℝ, 0 < A ∧ ∀ J : ℕ, 2 ≤ J → C.spacing J ≤ C.ρ/(m:ℝ) →
      ∃ b, R.ChargeBound h (C.c + A * C.spacing J^2) b C.bandSet (C.rounded J) := by
  obtain ⟨B,K,A,_,_,hA,hg⟩ := R.finiteGrid_proof hd L h C H m hm
  refine ⟨A,hA,fun J hj hf => ⟨B+K*C.spacing J,fun s hs n => ?_⟩⟩
  obtain ⟨hu,hv,h₁,h₂,h₃⟩ := hg J hj hf s hs n
  rw [H.real_charge hj hs,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  rw [integral_sub hv hu] at h₃
  linarith [(abs_le.mp h₁).2]

end OWMR.Retail
