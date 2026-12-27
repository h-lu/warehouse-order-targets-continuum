module

public import Solution.WordEvent

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

theorem target_reflect (R : Retail) (h : ℝ) (μ : Measure (R.Pair L)) :
    R.targets h μ = (R.positiveP μ).map (fun p => R.U h - p) := by
  rw [positiveP,Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem Stationary.positive_apply (hq : R.Stationary μ Q) (t : ℕ) {B : Set ℝ}
    (hb : MeasurableSet B) :
    R.positiveP μ B =
      Q {u | (u t).1.2.2 ∈ B ∧ 0 < R.order (u t).1.1 (u t).1.2} := by
  rw [positiveP,Measure.map_apply (by fun_prop) hb,
    Measure.restrict_apply (hb.preimage (by fun_prop)),← hq.2.1 t,
    marginal,Measure.map_apply (by fun_prop)
      ((hb.preimage (by fun_prop)).inter (measurableSet_lt measurable_const R.cont_order.measurable))]
  rfl

theorem Varying.in_support (A : R.Varying W) (H : R.Ready h C) (hu : R.Minimizes h μ) :
    W.interval ⊆ (R.positiveP μ).support := by
  obtain ⟨Q,_,_,_,hq,_⟩ := (R.stationary_proof _ _ hu.1.1).1
  let n := C.m+W.k
  have hm := hq.1.window_law n (n-n)
  have he := (A.event H hu hq (t := n) le_rfl).2
  intro x hx
  obtain ⟨w,hw,rfl⟩ := A.image hx
  refine (Measure.mem_support_iff_forall _).mpr fun O hO => ?_
  obtain ⟨V,hv,ho,ht⟩ := mem_nhds_iff.mp hO
  obtain ⟨B,hb,hp,hs,hf⟩ := A.open_image ho hw ht
  have hQ := hp.trans_eq (hm.measure_preimage hb.nullMeasurableSet).symm
  refine lt_of_lt_of_le ?_ (measure_mono hv)
  rw [hq.positive_apply n ho.measurableSet]
  apply hQ.trans_le
  apply measure_mono_ae
  filter_upwards [he] with u hy hy'
  obtain ⟨_,hq',hz⟩ := hy (hs hy')
  exact ⟨hz.symm ▸ hf hy',A.pos.trans_le hq'⟩

theorem interval_proof (R : Retail) : R.intervalGoal := by
  intro L h C μ H hu W A
  have hs := A.in_support H hu.1
  refine ⟨hs,?_,fun Q hq _ ht => A.event H hu.1 hq ht⟩
  rw [R.target_reflect]
  intro x hx
  have hx' : R.U h - x ∈ W.interval := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hy := support_image_mem (f := fun y => R.U h - y) (by fun_prop) (by fun_prop) (hs hx')
  rwa [sub_sub_cancel] at hy

end OWMR.Retail
