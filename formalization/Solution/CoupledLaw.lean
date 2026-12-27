module

public import Solution.BandLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem coincidence_le {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {Q : Measure Ω} {μ ν : Measure Y} {x y : ℕ → Ω → Y} {S : ℕ → Set Ω}
    (hx : ∀ n, MeasurePreserving (x n) Q μ) (hy : ∀ n, MeasurePreserving (y n) Q ν)
    (ht : Tendsto (fun n => Q (S n)) atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ ω ∂Q, ω ∉ S n → x n ω = y n ω) : μ ≤ ν := by
  apply Measure.le_intro
  intro U hU _
  have hl := (tendsto_const_nhds (x := ν U)).add ht
  rw [add_zero] at hl
  refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
  rw [← (hx n).measure_preimage hU.nullMeasurableSet,
    ← (hy n).measure_preimage hU.nullMeasurableSet]
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [he n] with ω hw hω
  exact or_iff_not_imp_right.mpr fun h => show y n ω ∈ U from (hw h) ▸ hω

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {μ ν : Measure (R.Pair L)} {Q : Measure (R.Joint L)}

theorem Ready.merges_pairs (H : R.Ready h C) (hu : R.Minimizes h μ) (hv : R.Minimizes h ν)
    (hq : R.Marginals Q μ ν) (n : ℕ) :
    ∀ᵐ u ∂Q, (fun t => (u t).2) ∉ C.misses n →
      (u (n*C.m)).1.1 = (u (n*C.m)).1.2 := by
  filter_upwards [R.fresh_ae hq.1.1,ae_of_ae_map R.measurable_one.aemeasurable
    (H.stationary_path hu hq.2.1),ae_of_ae_map R.measurable_two.aemeasurable
    (H.stationary_path hv hq.2.2)] with u hd hx hy hm
  unfold Control.misses at hm
  simp only [mem_ofPred_eq] at hm
  push Not at hm
  obtain ⟨j,hj,hg⟩ := hm
  have he := H.synchronizes hx.1 hy.1 hd hg (n := n*C.m)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj)
  have ha := congrArg Prod.fst (congrFun hx.2 (n*C.m))
  have hb := congrArg Prod.fst (congrFun hy.2 (n*C.m))
  exact ha.trans ((congrArg (fun s => (s,C.f s)) he).trans hb.symm)

theorem Ready.unique_measure (H : R.Ready h C) (hu : R.Minimizes h μ) (hv : R.Minimizes h ν) :
    μ = ν := by
  obtain ⟨Q,hq⟩ := R.coupling_proof L μ ν hu.1.1 hv.1.1
  have := hq.1.1.1
  let S := fun n => {u : R.Joint L | (fun t => (u t).2) ∈ C.misses n}
  obtain ⟨θ,hθ,he⟩ := H.trials
  have ht : Tendsto (fun n => Q (S n)) atTop (𝓝 0) := by
    have hm : MeasurePreserving (fun u t => (u t).2) Q R.stream := by
      simpa only [Function.comp_def,zero_add] using
        measurePreserving_snd.comp (R.fresh_future hq.1.1 0)
    have hl := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1 hθ.2)
    rw [ENNReal.ofReal_zero] at hl
    exact hl.congr' (Eventually.of_forall fun n =>
      ((hm.measure_preimage (C.misses_measurable n).nullMeasurableSet).trans (he n)).symm)
  have h₁ (n) : MeasurePreserving (fun u => (u (n*C.m)).1.1) Q μ :=
    (show MeasurePreserving (fun u => (u (n*C.m)).1) (Q.map R.one) μ from
      ⟨by fun_prop,hq.2.1.2.1 _⟩).comp ⟨R.measurable_one,rfl⟩
  have h₂ (n) : MeasurePreserving (fun u => (u (n*C.m)).1.2) Q ν :=
    (show MeasurePreserving (fun u => (u (n*C.m)).1) (Q.map R.twoPlans) ν from
      ⟨by fun_prop,hq.2.2.2.1 _⟩).comp ⟨R.measurable_two,rfl⟩
  have h₃ := H.merges_pairs hu hv hq
  exact le_antisymm (coincidence_le h₁ h₂ ht h₃)
    (coincidence_le h₂ h₁ ht fun n => (h₃ n).mono fun _ h hm => (h hm).symm)

end OWMR.Retail
