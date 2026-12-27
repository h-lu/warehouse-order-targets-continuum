module

public import Solution.NullTest

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}


theorem ac_of_test {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {g : Ω → ℝ} (hg : Measurable g) {M : Measure ℝ}
    (he : ∀ K : Set ℝ, IsCompact K → M K = 0 → ν (g ⁻¹' K) = 0)
    {c : ℝ} (hc : 0 < c) (ht : ∀ f, R.Test C f →
      c * (∫ x in W.interval, f x)^2 ≤ ∫ ω, (f (g ω))^2 ∂ν) :
    volume.restrict W.interval ≪ M := by
  have hi : IsFiniteMeasure (volume.restrict W.interval) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hn
  rw [hs.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hK hk
  have hu := thin_integral (volume.restrict W.interval) hk.isClosed
  have hv := thin_null hg hk.isClosed (he K hk (measure_mono_null hK hn))
  have htest (n : ℕ) : R.Test C (thin K n) :=
    ⟨(thin_cont _ _).continuousOn,fun x _ => (thin_mem K n x).1⟩
  have hl : c * ((volume.restrict W.interval).real K)^2 ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hu.pow 2)) hv
      (Eventually.of_forall fun n => ht _ (htest n))
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hne
  exact (mul_pos hc (sq_pos_of_ne_zero hne)).not_ge hl

theorem Varying.absolute (A : R.Varying W) (H : R.Ready h C) (hu : R.UniqueLaw h C μ)
    (hd : R.ClosedDensities) : volume.restrict W.interval ≪ R.positiveP μ := by
  obtain ⟨Q,_,_,_,hq,_⟩ := (R.stationary_proof _ _ hu.1.1.1).1
  have := hq.1.1.1
  obtain ⟨c,hc,ht⟩ := R.mass_proof hd _ _ _ _ H hu W A
  let n := C.m+W.k
  have hg : Measurable (fun u : R.Process L => (u n).1.2.2) := (measurable_pi_apply n).fst.snd.snd
  refine ac_of_test (ν := Q.restrict (W.event n)) hg (fun K hk hn => ?_) hc
    (fun f T => (ht _ hq f T n le_rfl).2)
  rw [hq.positive_apply n hk.measurableSet] at hn
  rw [Measure.restrict_apply (hk.measurableSet.preimage hg)]
  refine measure_mono_null_ae ?_ hn
  filter_upwards [(A.event H hu.1 hq (t := n) le_rfl).2] with u he hw
  exact ⟨hw.1,A.pos.trans_le (he hw.2).2.1⟩

end OWMR.Retail
