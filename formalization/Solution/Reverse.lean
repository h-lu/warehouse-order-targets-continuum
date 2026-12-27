module

public import Solution.TerminalValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {F : R.State L → (ℕ → R.Vec) → R.Process L}

namespace Ready
variable (H : R.Ready h C)
include H

theorem compare_positive (hs : s ∈ C.bandSet) (A : R.AdaptedPath F)
    (hp : ∀ D, R.InBox D → R.Possible s (F s D))
    (hi : Integrable (fun D => R.pathSum h (F s D) n) R.stream)
    (ht : ∀ D, R.InBox D → R.terminalDistance (C.trajectory s D) (F s D) n ≤ 1) :
    let change := fun D => C.V (R.clippedState (F s D) n) - C.V (C.walk s D n)
    let diff := fun D => R.pathSum h (F s D) n - R.pathSum h (C.trajectory s D) n + change D
    Integrable diff R.stream ∧ 0 ≤ (∫ D, diff D ∂R.stream) ∧
    ∀ D, R.InBox D → |change D| ≤
      (C.K (C.radius+1) + 1) * R.terminalDistance (C.trajectory s D) (F s D) n := by
  intro change diff
  let X := fun D => R.positivePart (F s D)
  have hr (D) (hd : R.InBox D) : R.ReducedRun (fun j => (X D j).1) D := by
    have he : (fun k => (F s D k).2) = D := funext (A.1 s D)
    have hh := (hp D hd).clipped_run hs.1.1 (fun k => by rw [A.1]; exact hd k)
    rwa [he] at hh
  have P : R.RunLaw R.stream X := A.positive.run hr
  have hv (D) (hd : R.InBox D) := H.terminal_lip hs hd (w := F s D)
    ((hr D hd).reduced n) (ht D hd)
  have hc : ∀ᵐ D ∂R.stream, R.pathSum h (X D) n ≤ R.pathSum h (F s D) n :=
    R.stream_ae.mono fun D hd => Finset.sum_le_sum fun k _ => (hp D hd).clipped_cost H.prep.rate k
  have hx : Integrable (fun D => R.pathSum h (X D) n) R.stream :=
    hi.mono' (P.meas_sum _ _).aestronglyMeasurable
      ((P.sum_nonneg H.prep.rate n).and hc |>.mono fun _ hb => (abs_of_nonneg hb.1).le.trans hb.2)
  have h₀ : ∀ᵐ D ∂R.stream, (X D 0).1.1 = s := R.stream_ae.mono fun D hd => (hp D hd).1
  have hx₀ : Integrable (fun D => C.V (X D 0).1.1) R.stream :=
    (integrable_const _).congr (h₀.mono fun _ he => congrArg C.V he.symm)
  have hx₁ : Integrable (fun D => C.V (X D n).1.1) R.stream :=
    P.value_int H.prep (R.stream_ae.mono fun D hd => (hv D hd).1)
  have hu := H.walk_int hs n
  have hu₁ := H.walk_value hs n
  have hi' : Integrable change R.stream := hx₁.sub hu₁
  refine ⟨(hi.sub hu).add hi',?_,fun D hd => (hv D hd).2⟩
  have he := P.compare H.prep hx hx₀ hx₁
  rw [integral_congr_ae (h₀.mono fun _ he => congrArg C.V he),H.walk_equal hs n] at he
  change 0 ≤ ∫ D, R.pathSum h (F s D) n - R.pathSum h (C.trajectory s D) n +
    (C.V (X D n).1.1 - C.V (C.walk s D n)) ∂R.stream
  rw [integral_add,integral_sub hi hu,integral_sub hx₁ hu₁]
  · linarith [integral_mono_ae hx hi hc]
  · exact hi.sub hu
  · exact hi'

end Ready

theorem reverse_proof (R : Retail) : R.reverseGoal := by
  intro L h C H
  have hk := (H.prep.eqn.2.2.2.1 _ (add_nonneg H.prep.radius_pos.le zero_le_one)).2.1
  refine ⟨C.K (C.radius+1) + 1,add_pos_of_nonneg_of_pos hk zero_lt_one,fun J hj n hn s hs => ?_⟩
  obtain ⟨B,hB,hb⟩ := C.uniform_perturb h J n
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/B by positivity)] with l hl
  have hl' : 0 ≤ l := hl.1.le
  have hu' : B*l ≤ 1 := (mul_comm B l).le.trans ((le_div_iff₀ hB).mp hl.2)
  let F := fun s D => R.perturbed l (C.trajectory s D) (C.rounded J s D)
  have A : R.AdaptedPath F := H.reference_adapted.perturb (H.grid_adapted hj) l
  have hp (D) (_ : R.InBox D) : R.Possible s (F s D) :=
    perturbed_possible (u := C.trajectory s D) hs.1.1.1 (C.rounded J s D) l
  have he (D) (hd : R.InBox D) :
      R.terminalBound (C.trajectory s D) (F s D) n +
        |R.pathSum h (F s D) n - R.pathSum h (C.trajectory s D) n| ≤ 1 :=
    (hb _ _ (H.grid_run hj hs hd) l hl').2.trans hu'
  have hc (D) (hd : R.InBox D) :
      |R.pathSum h (F s D) n - R.pathSum h (C.trajectory s D) n| ≤ 1 :=
    (le_add_of_nonneg_left (R.terminal_nn (C.trajectory s D) (F s D) n)).trans (he D hd)
  have ht (D) (hd : R.InBox D) : R.terminalDistance (C.trajectory s D) (F s D) n ≤ 1 := by
    apply le_trans ((hp D hd).terminal_le (u := C.trajectory s D)
      (H.grid_run hj hs hd).reference (fun _ => rfl) hn)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (he D hd)
  have hi := sum_integrable_of_change (u := C.trajectory s) (v := F s)
    (H.walk_int hs n) (A.process s) hc
  exact H.compare_positive (F := F) (n := n) hs A hp hi ht

end OWMR.Retail
