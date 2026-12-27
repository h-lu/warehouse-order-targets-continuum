module

public import Solution.DeferredPath

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

theorem causal_joint {F : R.Joint L → R.Process L}
    (hq : R.Coupled Q) (hm : Measurable F) (hF : R.PastMap F)
    (hD : ∀ u t, (F u t).2 = (u t).2)
    (hs : ∀ᵐ u ∂Q, R.ReducedRun (fun j => (F u j).1) (fun j => (u j).2)) : R.CausalMap Q F := by
  refine ⟨hm, ⟨R.fresh_map hq.1 hm hF hD,?_⟩,Eventually.of_forall hD,fun t =>
    ⟨fun v => (F (R.fromView v) t).1,by fun_prop,Eventually.of_forall fun u =>
      (hF _ _ _ (R.fromView_seen u t)).symm⟩⟩
  rw [ae_all_iff]
  intro t
  apply (ae_map_iff hm.aemeasurable ?_).mpr
  · filter_upwards [hs] with u hu
    exact ⟨hu.reduced t,hu.allowed t,by rw [hD]; exact hu.step t⟩
  exact ((R.closed_reduced L).measurableSet.preimage (measurable_pi_apply t).fst.fst).inter
    (((R.closed_allowed L).measurableSet.preimage (measurable_pi_apply t).fst).inter
    (measurableSet_eq_fun (measurable_pi_apply (t+1)).fst.fst
      (R.cont_nextState.measurable.comp (measurable_pi_apply t))))

namespace DeferBounds
variable {c B : ℝ} (G : R.DeferBounds h κ γ c B C)
include G

theorem sizes (S : Finset ℕ) (u : R.Joint L) (j) :
    R.defers κ γ S u j ∈ Icc 0 (γ * R.discrepancy κ u j) := by
  have hn := mul_nonneg G.pos.le (R.discrepancy_mem κ u j).1
  unfold defers
  split <;> simp [hn]

theorem causal (hq : R.Coupled Q) (S : Finset ℕ) :
    R.CausalMap Q (R.deferred κ γ S) :=
  causal_joint hq (R.meas_deferred _ _ _) (R.past_deferred _ _ _) (fun _ _ => rfl)
    (hq.runs.mono fun u hu => hu.mid.restore_run hu.box (G.within hu (G.sizes S u)))

end DeferBounds
end OWMR.Retail
