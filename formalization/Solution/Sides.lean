module

public import Solution.FrontCurve

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a h c : ℝ} {W : R.State L → ℝ}
  {ε : ℝ}

theorem add_right_nhds (b : ℝ) : Tendsto (fun ε => b+ε) (𝓝[>] 0) (𝓝[>] b) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin fun ε he => lt_add_of_pos_right _ he⟩
  simpa using (tendsto_const_nhds (x := b)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))

theorem add_left_nhds (b : ℝ) : Tendsto (fun ε => b+ε) (𝓝[<] 0) (𝓝[<] b) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin fun ε he => add_lt_of_neg_right _ he⟩
  simpa using (tendsto_const_nhds (x := b)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ)) (a := 0)))

namespace FixedValue
variable (H : R.FixedValue h a c W)
include H

theorem var_eq (hs : s ∈ R.fixedSet L a) (hy : R.slide L ε s ∈ R.fixedSet L a) (K : ℝ) :
    R.variation a K W L ε s =
      (R.fixedW h a W (R.tail s) s.1 (R.front s + ε) -
        R.fixedW h a W (R.tail s) s.1 (R.front s) - h*ε)/|ε| := by
  have he := H.identity hy
  rw [R.tail_slide,R.slide_last] at he
  change R.fixedW _ _ W _ s.1 _ = _ at he
  rw [variation,ite_eq_left ⟨hs,hy⟩,he,H.identity hs]
  ring

theorem right_limit (hs : R.SlideRoom a L s) (K : ℝ) :
    Tendsto (fun ε => R.variation a K W L ε s) (𝓝[>] 0) (𝓝 (R.rightW h a W s - h)) := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (H.w_diff hs).2.hasDerivWithinAt
  refine ((ht.comp (add_right_nhds _)).sub_const h).congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hs] with ε he hy
  have hp : 0 < ε := he
  rw [Function.comp_apply,slope_def_field,H.var_eq hs.mem hy,abs_of_pos hp,add_sub_cancel_left]
  field_simp

theorem left_limit (hs : R.SlideRoom a L s) (K : ℝ) :
    Tendsto (fun ε => R.variation a K W L ε s) (𝓝[<] 0) (𝓝 (h - R.leftW h a W s)) := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (H.w_diff hs).1.hasDerivWithinAt
  refine ((ht.comp (add_left_nhds _)).const_sub h).congr' ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hs] with ε he hy
  have hp : ε < 0 := he
  rw [Function.comp_apply,slope_def_field,H.var_eq hs.mem hy,abs_of_neg hp,add_sub_cancel_left]
  field_simp [hp.ne]
  ring

end FixedValue
end OWMR.Retail
