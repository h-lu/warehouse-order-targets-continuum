module

public import Solution.Runs

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {D : ℕ → R.Vec}

theorem Control.misses_prob (C : R.Control L) (n : ℕ) :
    R.stream (C.misses n) = R.words C.m C.goodWordᶜ ^ n := by
  have he (n) : R.experiment trivialSeed {ω | ω.2 ∈ C.misses n} = R.stream (C.misses n) :=
    measurePreserving_snd.measure_preimage (C.misses_measurable n).nullMeasurableSet
  induction n with
  | zero => simp [Control.misses]
  | succ n ih =>
    rw [← he,C.misses_succ,pow_succ]
    exact (R.block_product (C.misses_adapted trivialSeed n) C.good_measurable.compl).trans
      (congrArg (· * _) ((he n).trans ih))

namespace Ready

variable (H : R.Ready h C)
include H

theorem miss_lt : R.words C.m C.goodWordᶜ < 1 := by
  have he : C.goodWord = univ.pi (fun _ => C.U) := by ext; simp [Control.goodWord]
  have hp : 0 < R.words C.m C.goodWord := by
    rw [he,words,Measure.pi_pi]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using pos_iff_ne_zero.mpr (pow_ne_zero C.m H.mass.ne')
  rw [prob_compl_eq_one_sub C.good_measurable]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'

theorem trials :
    ∃ θ ∈ Ico (0:ℝ) 1, ∀ n, R.stream (C.misses n) = ENNReal.ofReal (θ^n) := by
  let θ := (R.words C.m C.goodWordᶜ).toReal
  have hn : 0 ≤ θ := ENNReal.toReal_nonneg
  refine ⟨θ,⟨hn,?_⟩,fun n => ?_⟩
  · simpa [θ] using (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr H.miss_lt
  · rw [C.misses_prob,ENNReal.ofReal_pow hn,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem synchronizes (hs : s ∈ C.bandSet) (ht : t ∈ C.bandSet) (hd : ∀ j, D j ∈ R.box)
    {k : ℕ} (hk : (fun j : Fin C.m => D (k+j.val)) ∈ C.goodWord)
    {n : ℕ} (hn : k+C.m ≤ n) : C.walk s D n = C.walk t D n := by
  obtain ⟨x,_,_,hx⟩ := H.merge _ hk
  apply C.walk_same D _ hn
  rw [C.walk_block,C.walk_block,hx _ (H.walk_in hs hd _),hx _ (H.walk_in ht hd _)]

theorem eventually_good :
    ∀ᵐ D ∂R.stream, ∃ k, (fun j : Fin C.m => D (k+j.val)) ∈ C.goodWord := by
  obtain ⟨θ,hθ,he⟩ := H.trials
  have ht := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1 hθ.2)
  rw [ENNReal.ofReal_zero] at ht
  refine ae_iff.mpr (le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n => ?_)) bot_le)
  rw [← he]
  exact measure_mono fun _ h k _ h' => h ⟨k*C.m,h'⟩

end Ready

theorem coalescence_proof (R : Retail) : R.coalescenceGoal := by
  intro L h C H
  obtain ⟨θ,hθ,he⟩ := H.trials
  refine ⟨θ,hθ,fun s hs t ht n => ?_⟩
  rw [← he]
  apply measure_mono_ae
  filter_upwards [R.stream_ae] with D hd hm k hk h'
  obtain ⟨j,hj,hne⟩ := hm
  exact hne (H.synchronizes hs ht hd h'
    (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ hk).trans hj))

end OWMR.Retail
