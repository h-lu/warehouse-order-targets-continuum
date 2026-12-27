module

public import Solution.TailState

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {h a c : ℝ} {V : R.State L → ℝ}
  {v : R.Vec}

namespace FixedValue
variable (H : R.FixedValue h a c V)
include H

theorem identity (hs : s ∈ R.fixedSet L a) :
    R.fixedW h a V (R.tail s) s.1 (R.front s) = c+V s - R.refCost h + h*R.front s := by
  apply IsLeast.csInf_eq
  obtain ⟨f,_,he⟩ := H.2.2.2.2.1
  obtain ⟨hv,heq⟩ := he s hs
  rw [R.fixed_objective] at heq
  refine ⟨⟨f s,hv.2,hv.1.2,hv.1.1.1,by linarith⟩,?_⟩
  rintro _ ⟨w,hw,hr,hb,rfl⟩
  have hl := H.le hs (v := w) ⟨⟨⟨hb,hs.2.1⟩,hr⟩,hw⟩
  rw [R.fixed_objective] at hl
  linarith

theorem split_iff (hs : s ∈ R.fixedSet L a) (hv : R.Allowed s (v,a)) :
    R.fixedW h a V (R.tail s) s.1 (R.front s) ≤ R.fixedJ h a V (R.tail s) v ∧
    (R.FixedMin h a c V s v ↔ R.fixedJ h a V (R.tail s) v =
      R.fixedW h a V (R.tail s) s.1 (R.front s)) := by
  have hl := H.le hs hv
  rw [R.fixed_objective] at hl
  rw [H.identity hs,FixedMin,R.fixed_objective,and_iff_right hv]
  exact ⟨by linarith,by constructor <;> intro h <;> linarith⟩

theorem process (ha : a ≤ 0) (hs : s ∈ R.fixedSet L a) :
    ∃ Q, R.FixedProcess h a c V s Q := by
  obtain ⟨f,hf,he⟩ := H.2.2.2.2.1
  obtain ⟨π,hu⟩ := R.uses_exists (hf.prodMk (measurable_const (a := a))) s trivialSeed
  have hπ := R.follows_fixed ha hs (f := f) (fun _ hx => (he _ hx).1) hu
  have hm := (R.record_map (f := R.path s π) (R.path_adapted s π)).aemeasurable (μ := R.experiment trivialSeed)
  have h₀ : ∀ᵐ u ∂R.induced s π, (u 0).1.1 = s :=
    (ae_map_iff hm (measurableSet_eq_fun (measurable_pi_apply 0).fst.fst measurable_const)).mpr
      (Eventually.of_forall fun _ => rfl)
  have h₁ : ∀ᵐ u ∂R.induced s π, ∀ t, (u t).1.1 ∈ R.fixedSet L a ∧
      (u t).1.2 = (f (u t).1.1,a) := by
    refine ae_all_iff.mpr fun t => (ae_map_iff hm
      (((R.fixed_closed L a).measurableSet.preimage (measurable_pi_apply t).fst.fst).inter
        (measurableSet_eq_fun (measurable_pi_apply t).fst.snd
          ((hf.comp (measurable_pi_apply t).fst.fst).prodMk measurable_const)))).mpr ?_
    filter_upwards [hπ,hu] with ω hω he'
    exact ⟨(hω t).1,he' t⟩
  refine ⟨_,R.induced_lawful (R.fixed_follows hπ),?_⟩
  filter_upwards [h₀,h₁] with u hx hy
  refine ⟨hx,fun t => ⟨(hy t).1,congrArg Prod.snd (hy t).2,?_⟩⟩
  rw [(hy t).2]
  exact he _ (hy t).1

end FixedValue

theorem fixedIdentity_proof (R : Retail) : R.fixedIdentityGoal := by
  intro L h _ a ha c V H s hs
  dsimp only
  exact ⟨by rw [H.identity hs]; ring,fun _ => H.split_iff hs,H.process ha.2.le hs⟩

end OWMR.Retail
