module

public import Solution.SwapScalar

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {s : R.State L} {x y : ℝ} {n j : ℕ} {D : ℕ → R.Vec}

theorem Varying.resample (A : R.Varying W) {g : (Fin (C.m+W.k) → R.Vec) → ℝ}
    (hi : IntegrableOn g W.rect) :
    IntegrableOn (fun w => ∫ x in Icc W.α W.β, g (W.replace w x)) W.rect ∧
      (∫ w in W.rect, ∫ x in Icc W.α W.β, g (W.replace w x)) =
        (W.β-W.α) * ∫ w in W.rect, g w := by
  let μ := volume.restrict W.rect
  let ν := volume.restrict (Icc W.α W.β)
  have hp : Integrable (fun q : W.Coordinate => g q.1) (μ.prod ν) := hi.comp_fst _
  have hq : Integrable (fun q : W.Coordinate => g (W.replace q.1 q.2)) (μ.prod ν) :=
    (W.swap_preserves.integrable_comp hp.aestronglyMeasurable).mpr hp
  refine ⟨hq.integral_prod_left,?_⟩
  have ht : (∫ q : W.Coordinate, g (W.replace q.1 q.2) ∂μ.prod ν) =
      ∫ q : W.Coordinate, g q.1 ∂μ.prod ν := pull_mean W.swap_preserves hp
  rw [integral_prod _ hq,integral_fun_fst,smul_eq_mul] at ht
  have hu : ν.real univ = W.β-W.α := by
    rw [show ν = _ from rfl,measureReal_restrict_apply_univ,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr A.width_pos.le)]
  rw [hu] at ht
  exact ht

theorem Varying.rect_volume (A : R.Varying W) : 0 < volume.real W.rect := by
  obtain ⟨w,hw,_⟩ := A.sides.mid
  exact ENNReal.toReal_pos (ne_of_gt (Measure.measure_pos_of_mem_nhds _ hw))
    (isCompact_Icc.measure_lt_top.ne)

end OWMR.Retail
