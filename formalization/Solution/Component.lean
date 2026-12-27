module

public import Solution.MassAC

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}


theorem reflect_component {M N : Measure ℝ} [IsFiniteMeasure M]
    (hm : M ≠ 0) (hv : M ≪ volume) (ha : M ≪ N) (a : ℝ) :
    HasAC (N.map fun x => a-x) := by
  let U := M ⊓ N
  have hh : U ≤ M := inf_le_left
  have hl : U ≤ N := inf_le_right
  have := isFiniteMeasure_of_le M hh
  have hu : U ≠ 0 := by
    intro he
    have hd : Disjoint M N := disjoint_iff.mpr he
    obtain ⟨S,_,hs,ht⟩ := Measure.mutuallySingular_iff_disjoint.mpr hd
    have hf := measure_union_null hs (ha ht)
    rw [union_compl_self,Measure.measure_univ_eq_zero] at hf
    exact hm hf
  have hf : Measurable (fun x : ℝ => a-x) := by fun_prop
  refine ⟨U.map (fun x => a-x),inferInstance,(Measure.map_ne_zero_iff hf.aemeasurable).mpr hu,
    Measure.map_mono hl hf,?_⟩
  have he := ((Measure.absolutelyContinuous_of_le hh).trans hv).map hf
  rwa [Measure.map_sub_left_eq_self volume a] at he

theorem component_proof (R : Retail) : R.componentGoal := by
  intro hd L h C μ H hu W A
  have he := A.absolute H hu hd
  have hi : IsFiniteMeasure (volume.restrict W.interval) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hm : volume.restrict W.interval ≠ 0 := by
    rw [ne_eq,← Measure.measure_univ_eq_zero,Measure.restrict_apply_univ,WordData.interval,Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr A.strict)).ne'
  refine ⟨he,?_⟩
  rw [R.target_reflect]
  exact reflect_component hm (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) he _

end OWMR.Retail
