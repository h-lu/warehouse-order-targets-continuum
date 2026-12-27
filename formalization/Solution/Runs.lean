module

public import Solution.Coupling

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s : R.State L} {D : ℕ → R.Vec}

namespace Ready

variable (H : R.Ready h C)
include H

theorem prep : R.Prepared h C := H.1
theorem actions : R.BandActions h C := H.2.1
theorem reset : R.Reset C := H.2.2
theorem near : R.NearOrders h C :=
  ⟨H.prep,H.actions.1,H.actions.2.1,H.actions.2.2.2.2.1⟩
theorem rect : R.InsideBox C.lo C.hi C.ρ := by
  have hr := H.reset
  exact ⟨hr.1,hr.2.2.1,by linarith [hr.2.2.2.2.1,H.near.pos]⟩
theorem mass : 0 < R.day C.U := H.reset.2.2.2.2.2.1
theorem mpos : 0 < C.m := H.reset.2.1
theorem merge (w : Fin C.m → R.Vec) (hw : ∀ j, w j ∈ C.U) :
    ∃ x ∈ C.bandSet, 0 < C.q x ∧ ∀ s ∈ C.bandSet, C.after s w C.m = x :=
  H.reset.2.2.2.2.2.2.2 w hw
theorem shipment (hs : s ∈ C.bandSet) {d : R.Vec} (hd : d ∈ C.U) (i) :
    C.ρ < (R.decode (C.update s d) (C.f (C.update s d))).2 i :=
  H.reset.2.2.2.2.2.2.1 s hs d hd i
theorem unique (hs : s ∈ C.bandSet) {a : R.Action} :
    R.Optimal h C.c C.V s a ↔ a = C.f s := (H.actions.2.2.2.2.2.2.1 s hs).2.1 a
theorem cont : ContinuousOn C.f C.bandSet := H.actions.2.2.2.2.2.2.2.1
theorem margin : ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ C.bandSet, ∀ i,
    R.u i h - (C.f s).1 i ∈ Icc ε (R.endpoint i - ε) := H.actions.2.2.2.2.2.2.2.2
theorem walk_in (hs : s ∈ C.bandSet) (hd : ∀ j, D j ∈ R.box) (n : ℕ) :
    C.walk s D n ∈ C.bandSet := by
  induction n with
  | zero => exact hs
  | succ n ih => exact H.near.update ih (hd n)

end Ready

namespace Control
variable (C)

def goodWord := {w : Fin C.m → R.Vec | ∀ j, w j ∈ C.U}

theorem good_measurable : MeasurableSet C.goodWord := by
  unfold goodWord
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (R.open_rectangle C.lo C.hi).measurableSet.preimage (measurable_pi_apply j)

def misses (n : ℕ) : Set (ℕ → R.Vec) :=
  {D | ∀ k < n, (fun j : Fin C.m => D (k*C.m+j.val)) ∉ C.goodWord}

theorem misses_succ (n : ℕ) :
    C.misses (n+1) = C.misses n ∩
      {D | (fun j : Fin C.m => D (n*C.m+j.val)) ∈ C.goodWordᶜ} := by
  ext D
  simp only [misses,mem_inter_iff,mem_ofPred_eq,mem_compl_iff,Nat.forall_lt_succ_right]

theorem misses_measurable (n : ℕ) : MeasurableSet (C.misses n) := by
  induction n with
  | zero => simp [misses]
  | succ n ih =>
    rw [misses_succ]
    exact ih.inter (C.good_measurable.compl.preimage (by fun_prop))

theorem misses_adapted (z : Seed) (n : ℕ) :
    MeasurableSet[R.info z (n*C.m)] {ω | ω.2 ∈ C.misses n} := by
  change MeasurableSet[R.info z (n*C.m)] {ω | ∀ k < n,
    (fun j : Fin C.m => ω.2 (k*C.m+j.val)) ∉ C.goodWord}
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun k : ℕ => MeasurableSet.iInter fun hk : k < n =>
    C.good_measurable.compl.preimage ?_
  refine @Measurable.of_eval _ _ _ (R.info z (n*C.m)) _ _ fun j => R.demand_adapted z ?_
  exact (Nat.add_lt_add_left j.isLt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk)

end Control
end OWMR.Retail
