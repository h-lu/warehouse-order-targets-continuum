module

public import Solution.FixedAverage

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {μ : Measure (R.Pair L)} {h a c : ℝ} {V : R.State L → ℝ}

theorem fixed_support (ha : a ≤ 0) (hu : R.Invariant μ) (hp : ∀ᵐ q ∂μ, q.2.2 = a) :
    μ.fst.support ⊆ R.fixedSet L a := by
  obtain ⟨Q,_,_,_,H,_⟩ := (R.stationary_proof _ _ hu).1
  have hf : ∀ᵐ u ∂Q, ∀ t, (u t).1.2.2 = a := by
    refine ae_all_iff.mpr fun t => ?_
    rw [← H.2.1 t] at hp
    exact ae_of_ae_map (measurable_pi_apply t).fst.aemeasurable hp
  refine R.stationary_subset H (R.fixed_closed _ _) ?_
  filter_upwards [hf,H.1.2,R.fresh_ae H.1.1] with u he hh hd
  filter_upwards [eventually_ge_atTop (L:ℕ)] with t ht
  have hb := R.profile_later (L := L) (T := R.LA L) (x := fun j => (u j).1)
    (D := fun j => (u j).2) hd (fun _ => (hh _).2.2) (fun j => by rw [he,sub_self]; exact ha) ht
  refine R.fixed_iff.mpr ⟨(hh t).1,?_,hb⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (L.pos.trans_le ht))
  rw [(hh j).2.2,R.next_back,he]
  exact le_add_of_nonneg_right (R.sum_nonneg (hd j).1)

theorem fst_on {X : Set (R.State L)} (hX : μ.fst.support ⊆ X) :
    ∀ᵐ q ∂μ, q.1 ∈ X :=
  ae_of_ae_map measurable_fst.aemeasurable ((show ∀ᵐ s ∂μ.fst, s ∈ μ.fst.support from Measure.support_mem_ae).mono
    fun _ hx => hX hx)

namespace FixedValue
variable {R : Retail} {V : R.State L → ℝ} {μ : Measure (R.Pair L)} (H : R.FixedValue h a c V)
include H

theorem integral (ha : a ≤ 0) (hu : R.Invariant μ) (hx : μ.fst.support ⊆ R.fixedSet L a) :
    Integrable V μ.fst := by
  have := hu.1
  obtain ⟨K,_,hk⟩ := H.2.2.2.1
  have hs : ∀ᵐ s ∂μ.fst, s ∈ R.fixedSet L a :=
    (show ∀ᵐ s ∂μ.fst, s ∈ μ.fst.support from Measure.support_mem_ae).mono fun _ hs => hx hs
  refine Integrable.of_bound ((H.test ha).meas.aestronglyMeasurable.congr
    (hs.mono fun _ hs => (R.patch_eq _ hs.1).trans (R.fixedTest_eq V hs))) K ?_
  filter_upwards [hs] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (H.nonneg hs)]
  exact (hk s hs).1.2

theorem invariant (hh : h ∈ R.rates) (ha : a ≤ 0)
    (hu : R.Invariant μ) (hp : ∀ᵐ q ∂μ, q.2.2 = a) :
    μ.fst.support ⊆ R.fixedSet L a ∧ ENNReal.ofReal c ≤ R.lawCost h μ := by
  have := hu.1
  have hx := R.fixed_support ha hu hp
  refine ⟨hx,?_⟩
  rcases eq_or_lt_of_le (le_top (a := R.lawCost h μ)) with he|hl
  · rw [he]; exact le_top
  have hc : 0 ≤ᵐ[μ] fun q => R.cost h q.1 q.2 :=
    hu.2.1.mono fun _ hq => R.cost_nonneg hh hq.2.1.1
  have hi : Integrable (fun q => R.cost h q.1 q.2) μ :=
    ⟨(R.cont_cost h).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hc).mpr hl⟩
  have hj := H.integral ha hu hx
  obtain ⟨hn,hen⟩ := R.invariant_integral hu hj
  obtain ⟨hs,hes⟩ := R.fst_law_integral hj
  have hm : (∫ q, c + V q.1 ∂μ) ≤ ∫ q, R.objective h V q.1 q.2 ∂μ := by
    refine integral_mono_ae ((integrable_const c).add hs) (hi.add hn) ?_
    filter_upwards [R.fst_on hx,hp,hu.2.1] with q hq he hb
    have hl := H.le hq (v := q.2.1) (by rw [← he]; exact hb.2)
    rw [← he] at hl
    exact hl
  unfold objective at hm
  rw [integral_add (integrable_const _) hs,integral_add hi hn,hen,hes,integral_const,
    probReal_univ,one_smul] at hm
  exact (ENNReal.ofReal_le_ofReal (le_of_add_le_add_right hm)).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hi hc)

end FixedValue
end OWMR.Retail
