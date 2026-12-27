module

public import Solution.TerminalMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {B K : ℝ}

theorem MomentBound.path {u v : (ℕ → R.Vec) → R.Process L}
    (hb : R.MomentBound u v B) (hK : 0 ≤ K)
    (hk : ∀ i, ∀ x y : ℝ, |deriv (R.Gi i) x - deriv (R.Gi i) y| ≤ K * |x-y|)
    (hu : Integrable (fun D => R.pathSum h (u D) n) R.stream)
    (hv : Integrable (fun D => R.pathSum h (v D) n) R.stream)
    (hl : Integrable (fun D => R.linearTerm h (u D) (v D) n) R.stream) :
    (∫ D, R.pathSum h (v D) n - R.pathSum h (u D) n ∂R.stream) ≤
      (∫ D, R.linearTerm h (u D) (v D) n ∂R.stream) + K * ((n:ℝ) * B) := by
  have hi : Integrable (fun D => ∑ k ∈ Finset.range n, R.totalError (u D) (v D) k^2) R.stream :=
    integrable_finsetSum _ fun k _ => (hb k).1
  refine le_trans (integral_mono (hv.sub hu) (hl.add (hi.const_mul K))
    (fun D => path_upper h (u D) (v D) n hK hk)) ?_
  simp only [Pi.add_apply]
  rw [integral_add hl (hi.const_mul K),integral_const_mul,
    integral_finsetSum _ (fun k _ => (hb k).1)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum (g := fun _ => B) fun k _ => (hb k).2).trans_eq (by simp)) hK) _

namespace Ready
variable (H : R.Ready h C)
include H

theorem grid_int (hj : 2 ≤ J) (hs : s ∈ C.bandSet) (n : ℕ) :
    Integrable (fun D => R.pathSum h (C.rounded J s D) n) R.stream := by
  obtain ⟨a,ha⟩ := R.lip_charge (L := L) h
  refine sum_integrable_of_change (u := C.trajectory s) (v := C.rounded J s)
    (H.walk_int hs n) ((H.grid_adapted hj).process s)
    (B := (n:ℝ) * (a * C.spanBound J n)) (fun D hd => ?_)
  refine sum_of_pairs ha (fun k hk => ((H.grid_run hj hs hd).pair_norm k).trans ?_)
  have := H.spacing_pos hj
  unfold Control.spanBound
  gcongr

theorem walk_discrepancy (hs : s ∈ C.bandSet) (n : ℕ) :
    |(∫ D, R.pathSum h (C.trajectory s D) n ∂R.stream) - (n:ℝ)*C.c| ≤ C.S C.radius := by
  have he := H.walk_equal hs n
  rw [integral_const,probReal_univ,one_smul] at he
  have hp := H.prep.eqn.test.nonneg s hs.1.1
  have hq := H.prep.eqn.state_cost hs.1.1 (H.prep.norm hs.1)
  have hn : 0 ≤ ∫ D, C.V (C.walk s D n) ∂R.stream :=
    integral_nonneg_of_ae (R.stream_ae.mono fun _ hd =>
      H.prep.eqn.test.nonneg _ (H.walk_in hs hd n).1.1)
  have hu : (∫ D, C.V (C.walk s D n) ∂R.stream) ≤ C.S C.radius := by
    refine (integral_mono_ae (H.walk_value hs n) (integrable_const (C.S C.radius))
      (R.stream_ae.mono fun _ hd => ?_)).trans_eq (by simp)
    exact H.prep.eqn.state_cost (H.walk_in hs hd n).1.1 (H.prep.norm (H.walk_in hs hd n).1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Ready
end OWMR.Retail
