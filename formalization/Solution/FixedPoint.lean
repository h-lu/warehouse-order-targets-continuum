module

public import Solution.FixedPV

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {a h β : ℝ} {V U : R.State L → ℝ}

theorem FStep.op (H : R.FStep h a β U V) (ha : a ∈ Ioo (-R.LA L) 0)
    (hs : s ∈ R.fixedSet L a) : R.fixedOp h a β V s = U s := by
  have G := R.fixed_stage h β ha H.cont
  obtain ⟨v,hv,he⟩ := H.eq s hs
  obtain ⟨u,hu,hg⟩ := G.eq s hs
  exact le_antisymm ((G.le _ hs _ hv).trans_eq he.symm) ((H.le _ hs _ hu).trans_eq hg.symm)

theorem FStep.selector (H : R.FStep h a β U V) (ha : a ∈ Ioo (-R.LA L) 0) :
    ∃ f : R.State L → R.Vec, Measurable f ∧ ∀ s ∈ R.fixedSet L a, R.Allowed s (f s,a) ∧
      U s = R.dp h β V s (f s,a) := by
  obtain ⟨f,hm,he⟩ := R.fixed_opt h β ha H.cont
  exact ⟨f,hm,fun s hs => ⟨(he _ hs).1,(H.op ha hs).symm.trans (he _ hs).2⟩⟩

namespace FixedParams

variable (H : R.FixedParams L h a β)
include H

theorem op (hs : s ∈ R.fixedSet L a) :
    R.fixedOp h a β (R.fixedPV h a β) s = R.fixedPV h a β s := by
  have hs' := (H.limit hs).comp (tendsto_add_atTop_nat 1)
  have he := R.fixed_stage h β H.coord H.cont
  have hg := R.fixed_iter_step h β H.coord
  refine le_antisymm ?_ (le_of_tendsto hs' (Eventually.of_forall fun n =>
    (hg n).mono he H.coord.2.le H.discount.1 (fun _ => H.iter_le n) hs))
  have h₁ := hs'.add (H.small.const_mul β)
  rw [mul_zero,add_zero] at h₁
  exact ge_of_tendsto h₁ (Eventually.of_forall fun n =>
    he.compare (hg n) H.coord.2.le H.discount.1 (fun _ => H.error n) hs)

theorem stage : R.FStep (L := L) h a β (R.fixedPV h a β) (R.fixedPV h a β) := by
  have he := R.fixed_stage h β H.coord H.cont
  refine ⟨H.cont,fun s hs v hv => (H.op hs).ge.trans (he.le _ hs _ hv),fun s hs => ?_⟩
  rw [← H.op hs]
  exact he.eq s hs

theorem cap (hs : s ∈ R.fixedSet L a) {v : R.Vec}
    (hv : R.Allowed s (v,a)) (he : R.fixedPV h a β s = R.dp h β (R.fixedPV h a β) s (v,a)) :
    ∀ i, v i ≤ R.LA L :=
  (H.stage.trim H.coord.2.le H.rate H.discount.1 (fun _ hs _ => H.trim hs)
    hs hs rfl (fun _ => min_le_left _ _)).2 v hv he le_rfl

end FixedParams
end OWMR.Retail
