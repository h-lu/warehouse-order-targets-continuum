module

public import Solution.FixedEquation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {h a c : ℝ} {V : R.State L → ℝ}

theorem fixed_solution (R : Retail) (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0) :
    ∃ c V, R.FixedValue (L := L) h a c V := by
  obtain ⟨c,V,hl,_,hc⟩ := R.fixed_limit hh ha
  obtain ⟨_,H⟩ := hl.recover hh ha
  obtain ⟨f,hf,he⟩ := H.stage.selector ha
  refine ⟨c,V,hl,hc,H.convex,H.bound,⟨f,hf,fun s hs =>
    ⟨(he s hs).1,(he s hs).2.trans (R.dp_one _ _ _ _)⟩⟩,fun s hs =>
    ⟨H.short hs,fun v hv => ⟨R.fixed_integrable ha.2.le H.cont hs hv,
      (H.stage.le s hs v hv).trans (R.dp_one _ _ _ _).le,fun hmin => ?_⟩⟩⟩
  exact (H.stage.trim ha.2.le hh zero_le_one (fun _ hx _ hy => H.trim hx hy)
    hs hs rfl (fun i => min_le_left _ _)).2 v hv
      (hmin.2.trans (R.dp_one _ _ _ _).symm) le_rfl

namespace FixedValue
variable (H : R.FixedValue h a c V)
include H

theorem cont : ContinuousOn V (R.fixedSet L a) := by
  obtain ⟨K,hK,hk⟩ := H.2.2.2.1
  exact LipschitzOnWith.continuousOn (K := ⟨K,hK⟩)
    (lipschitzOnWith_iff_norm_sub_le.mpr fun s hs t ht => by
      rw [Real.norm_eq_abs]; exact (hk s hs).2 t ht)

theorem nonneg (hs : s ∈ R.fixedSet L a) : 0 ≤ V s := by
  obtain ⟨_,_,hk⟩ := H.2.2.2.1
  exact (hk s hs).1.1

theorem cap (hs : s ∈ R.fixedSet L a) {v : R.Vec} (hv : R.FixedMin h a c V s v) :
    ∀ i, v i ≤ R.LA L := (H.2.2.2.2.2 s hs).2 _ hv.1 |>.2.2 hv

theorem le (hs : s ∈ R.fixedSet L a) {v : R.Vec} (hv : R.Allowed s (v,a)) :
    c+V s ≤ R.objective h V s (v,a) := ((H.2.2.2.2.2 s hs).2 _ hv).2.1

theorem test (ha : a ≤ 0) : R.TestValue (R.fixedTest a V) :=
  R.fixed_test ha H.cont (fun _ => H.nonneg)

theorem stage : R.FStep h a 1 (fun s => c + V s) V := by
  obtain ⟨f,_,he⟩ := H.2.2.2.2.1
  refine ⟨H.cont,fun s hs v hv => (H.le hs hv).trans_eq (R.dp_one _ _ _ _).symm,
    fun s hs => ⟨f s,(he s hs).1,(he s hs).2.trans (R.dp_one _ _ _ _).symm⟩⟩

end FixedValue
end OWMR.Retail
