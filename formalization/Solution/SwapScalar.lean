module

public import Solution.Interpolate

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem invariant_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E →ₗ[ℝ] E) (hf : Function.Involutive f) :
    MeasurePreserving f μ μ := by
  have he : f.comp f = LinearMap.id := LinearMap.ext hf
  have hd := LinearMap.det_comp f f
  rw [he,LinearMap.det_id] at hd
  have hp : LinearMap.det f ≠ 0 := fun h => by simp [h] at hd
  have ha : |LinearMap.det f| = 1 := by
    nlinarith [abs_nonneg (LinearMap.det f),sq_abs (LinearMap.det f)]
  refine ⟨f.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hp,abs_inv,ha]
  simp

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {s : R.State L} {x y : ℝ} {n j : ℕ} {D : ℕ → R.Vec}

namespace WordData
variable (W)

abbrev Coordinate := (Fin (C.m+W.k) → R.Vec) × ℝ

def swapScalar : W.Coordinate →ₗ[ℝ] W.Coordinate where
  toFun u := (W.replace u.1 u.2,W.scalar u.1)
  map_add' u v := by
    refine Prod.ext (funext fun j => funext fun i => ?_) rfl
    by_cases hj : j = W.date
    · by_cases hi : i = W.store <;> simp [replace,hj,hi]
    · simp [replace,hj]
  map_smul' r u := by
    refine Prod.ext (funext fun j => funext fun i => ?_) rfl
    by_cases hj : j = W.date
    · by_cases hi : i = W.store <;> simp [replace,hj,hi]
    · simp [replace,hj]

theorem swap_involutive : Function.Involutive W.swapScalar := by
  rintro ⟨w,x⟩
  change (W.replace (W.replace w x) (W.scalar w),W.scalar (W.replace w x)) = _
  simp

theorem swap_preserves : MeasurePreserving W.swapScalar
    ((volume.restrict W.rect).prod (volume.restrict (Icc W.α W.β)))
    ((volume.restrict W.rect).prod (volume.restrict (Icc W.α W.β))) := by
  let S := W.rect ×ˢ Icc W.α W.β
  have hm : MapsTo W.swapScalar S S := fun _ hu =>
    ⟨WordData.replace_mem hu.1 hu.2,W.scalar_mem hu.1⟩
  have he : W.swapScalar ⁻¹' S = S := Set.ext fun u =>
    ⟨fun hu => W.swap_involutive u ▸ hm (show W.swapScalar u ∈ S from hu),fun hu => hm hu⟩
  have hs : MeasurableSet S := W.rect_closed.measurableSet.prod measurableSet_Icc
  have hvol : (volume : Measure (Fin (C.m+W.k) → R.Vec)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin (C.m+W.k) => (volume : Measure R.Vec))
  have ht := (invariant_linear (volume.prod volume) W.swapScalar W.swap_involutive).restrict_preimage hs
  rw [he] at ht
  rw [Measure.prod_restrict]
  exact ht

end WordData
end OWMR.Retail
