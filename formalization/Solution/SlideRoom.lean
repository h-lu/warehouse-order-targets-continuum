module

public import Solution.Slide

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a h c : ℝ} {W : R.State L → ℝ}
  {Q : Measure (R.Process L)} {t : ℕ}

def SlideRoom (a : ℝ) (t : ℕ) (s : R.State L) :=
  ∀ᶠ ε in 𝓝 0, R.slide t ε s ∈ R.fixedSet L a

theorem room_measurable (L : ℕ+) (a : ℝ) (t : ℕ) :
    MeasurableSet {s : R.State L | R.SlideRoom a t s} := by
  let K := fun n : ℕ => Metric.closedBall (0:ℝ) (1 / ((n:ℝ)+1))
  have he : {s : R.State L | R.SlideRoom a t s} =
      ⋃ n : ℕ, ⋂ ε ∈ K n, R.slide t ε ⁻¹' R.fixedSet L a := by
    ext s
    simp only [mem_ofPred,SlideRoom,Metric.nhds_basis_closedBall_inv_nat_succ.eventually_iff,
      mem_iUnion,mem_iInter,mem_preimage,K,true_and]
  rw [he]
  exact MeasurableSet.iUnion fun n => (isClosed_iInter fun ε => isClosed_iInter fun _ =>
    (R.fixed_closed _ _).preimage (R.cont_slide t ε)).measurableSet

theorem SlideRoom.mem {R : Retail} {s : R.State L} (hs : R.SlideRoom a t s) :
    s ∈ R.fixedSet L a := by simpa using Eventually.self_of_nhds hs

theorem total_positive_ae : ∀ᵐ D ∂R.day, 0 < ∑ i, D i := by
  have hn : ∀ᵐ D ∂R.day, ¬ (∑ i, D i) = 0 := ae_iff.mpr (by
    simp only [not_not]
    exact R.day_sum_null 0)
  exact (R.day_ae.and hn).mono fun _ h => lt_of_le_of_ne (R.sum_nonneg h.1.1) (Ne.symm h.2)

theorem FixedProcess.room {R : Retail} {s : R.State L} {W : R.State L → ℝ}
    {Q : Measure (R.Process L)} (HQ : R.FixedProcess h a c W s Q)
    (ha : a < 0) (hb : a < R.back s) :
    ∀ᵐ x ∂(R.marginal Q L).fst, R.SlideRoom a L x := by
  have h₀ : ∀ᵐ u ∂Q, 0 < ∑ i, (u 0).2 i := by
    have := HQ.1.1.1
    exact (measurePreserving_snd.comp (R.current_day HQ.1.1 0)).quasiMeasurePreserving.ae R.total_positive_ae
  rw [Measure.fst,marginal,Measure.map_map measurable_fst (measurable_pi_apply _).fst]
  refine (ae_map_iff ((measurable_pi_apply _).fst.fst).aemeasurable (R.room_measurable _ _ _)).mpr ?_
  filter_upwards [h₀,HQ.1.2,HQ.2,R.fresh_ae HQ.1.1] with u h₀ he hm hd
  have hs (j) : (u (j+1)).1.1 = R.nextState (u j).1.1 ((u j).1.2.1,a) (u j).2 := by
    rw [← (hm.2 j).2.1]; exact (he j).2.2
  have hl (j) (hj : 1 ≤ j) (ht : j ≤ (L:ℕ)) : R.SlideRoom a j (u j).1.1 := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [hs 0]
      unfold SlideRoom
      rw [← hm.1] at hb
      filter_upwards [eventually_lt_nhds (sub_pos.mpr hb),eventually_lt_nhds (neg_pos.mpr ha),
        eventually_gt_nhds (neg_neg_of_pos h₀)] with ε h₁ h₂ h₃
      exact R.slide_start (hm.2 0).1 (hm.2 0).2.2.1 (by linarith) (by linarith) (hd _)
        (by linarith)
    | succ j hj ih =>
      rw [hs j]
      exact (ih (by omega)).mono (fun _ hx => R.slide_in ha.le hj ht hx (hm.2 j).2.2.1 (hd j))
  exact hl _ L.pos le_rfl

end OWMR.Retail
