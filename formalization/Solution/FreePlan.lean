module

public import Solution.BaseOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ}

def freeAction (h a : ℝ) (s : R.State L) : R.Action :=
  (R.greedy h (R.front s),min (R.back s) a)

@[fun_prop] theorem cont_freeAction (h a : ℝ) :
    Continuous (R.freeAction (L := L) h a) := by
  unfold freeAction
  fun_prop

def freePlan (h a : ℝ) : R.Plan L z :=
  ⟨fun _ y => R.freeAction h a y.2.1, fun _ => (R.cont_freeAction h a).measurable.comp
    measurable_snd.fst⟩

theorem freePlan_step (hh : h ∈ R.rates) (a : ℝ) {s : R.State L} (hs : R.PhysicalState s)
    (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    let sa := R.path s (R.freePlan h a) ω t
    R.PhysicalState sa.1 ∧ R.Free sa.1 sa.2 ∧
      sa.2.2 = min (R.back sa.1) a ∧ R.Split h (R.front sa.1) sa.2.1 := by
  have hfree (t : ℕ) : R.Free (R.path s (R.freePlan h a) ω t).1
      (R.path s (R.freePlan h a) ω t).2 :=
    ⟨(R.greedy_split hh _).2.1,min_le_left _ _⟩
  refine ⟨?_,hfree t,rfl,R.greedy_split hh _⟩
  induction t with
  | zero => exact hs
  | succ t ih =>
    rw [R.path_step]
    exact R.next_physical ih (hfree t) _

theorem freePlan_average (hh : h ∈ R.rates) (a : ℝ) {s : R.State L}
    (hs : R.PhysicalState s) (z : Seed) :
    upperAverage (R.planTotal h s (R.freePlan (z := z) h a)) = ENNReal.ofReal (R.receipt L h a) := by
  let π : R.Plan L z := R.freePlan h a
  let f := fun t ω => R.cost h (R.path s π ω t).1 (R.path s π ω t).2
  have he (t : ℕ) (ω) : f t ω = R.m h (R.front (R.path s π ω t).1) :=
    (R.freePlan_step hh a hs ω t).2.2.2.2.2
  have hp (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
      (R.path s π ω t).2.2 = min (R.back (R.path s π ω t).1) a := rfl
  obtain ⟨C,hC⟩ := (show IsCompact (R.base_interval s a) from isCompact_Icc).exists_bound_of_continuousOn
    (R.cont_m hh).continuousOn
  have hm (t : ℕ) : Measurable (f t) :=
    (R.cont_cost h).measurable.comp (R.measurable_path s π t)
  refine R.average_receipt (f := f) hh L a hm (integrable_const C) ?_ ?_
  · filter_upwards [R.experiment_ae z] with ω hω
    intro t
    rw [he]
    exact ⟨R.m_nonneg hh _,(le_abs_self _).trans (hC _
      (R.front_base_mem (R.path_step s π ω) (hp ω) hω hs t))⟩
  · filter_upwards [R.experiment_ae z,R.filled_eventually z (a - R.back s) 0] with ω hω hτ
    obtain ⟨k,hk⟩ := hτ
    filter_upwards [eventually_ge_atTop k] with t ht
    have hr := R.base_reached (R.path_step s π ω) (hp ω) hω t
      (R.filled_mono hω ht hk).2
    rw [he,R.front_shift (R.path_step s π ω),hr]
    rfl

theorem freeValue_proof : R.freeValueGoal := by
  intro L h hh a ha s hs
  let z := trivialSeed
  let π : R.Plan L z := R.freePlan h a
  have hf : R.Follows R.PhysicalState R.Free s π :=
    Eventually.of_forall fun ω t => ⟨(R.freePlan_step hh a hs ω t).1,
      (R.freePlan_step hh a hs ω t).2.1⟩
  have hu := R.freePlan_average hh a hs z
  refine ⟨fun _ _ hπ => R.free_lower hh ha hπ,?_,z,π,hf,
    Eventually.of_forall fun ω t => (R.freePlan_step hh a hs ω t).2.2,hu⟩
  unfold relaxed
  refine le_antisymm (sInf_le ?_) ?_
  · exact ⟨z,π,hf,hu⟩
  apply le_sInf
  rintro _ ⟨z',ρ,hρ,rfl⟩
  exact (R.free_lower hh ha hρ).trans liminf_le_limsup

end OWMR.Retail
