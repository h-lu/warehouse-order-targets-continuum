module

public import Solution.FixedShadow

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a h β m : ℝ}

theorem fixed_lip (L : ℕ+) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h a β, R.FixedParams L h a β →
      ∀ s ∈ R.fixedSet L a, ∀ t ∈ R.fixedSet L a,
        |R.fixedPV h a β s - R.fixedPV h a β t| ≤ A * ‖s-t‖ := by
  obtain ⟨K,hK,hw⟩ := R.uniform_wait (R.LA L + R.total + R.LA L) ((L:ℕ)+1)
  obtain ⟨τ,hm,ht,hd⟩ := hw trivialSeed
  have hn : 0 ≤ R.slope R.Hmin * (1 + (R.n:ℝ)) * K :=
    mul_nonneg (mul_nonneg (R.slope_nonneg R.Hmin_rate) (by positivity)) hK
  refine ⟨_,hn,fun h a β H s hs t ht' => ?_⟩
  have hu := H.compare (R.short_fixed hs) (R.short_fixed ht')
    (R.short_norm H.coord.1 hs) (R.short_norm H.coord.1 ht') hK hm ht hd
  have hv := H.compare (R.short_fixed ht') (R.short_fixed hs)
    (R.short_norm H.coord.1 ht') (R.short_norm H.coord.1 hs) hK hm ht hd
  rw [norm_sub_rev] at hv
  rw [← H.short hs,← H.short ht']
  exact (abs_sub_le_iff.mpr ⟨hv,hu⟩).trans (mul_le_mul_of_nonneg_left (R.short_distance s t) hn)

def fixedInf (L : ℕ+) (h a β : ℝ) := sInf (R.fixedPV h a β '' R.fixedSet L a)

theorem FixedParams.glb {R : Retail} (H : R.FixedParams L h a β) :
    IsGLB (R.fixedPV h a β '' R.fixedSet L a) (R.fixedInf L h a β) :=
  isGLB_csInf (Nonempty.image _ ⟨0,R.fixed_zero H.coord.2.le _⟩)
    ⟨0,by rintro _ ⟨s,hs,rfl⟩; exact H.nonneg hs⟩

theorem FixedParams.norm_gain {R : Retail} (H : R.FixedParams L h a β) :
    (1-β)*R.fixedInf L h a β ∈ Icc 0 (R.trialGain L) := by
  have hp := sub_pos.mpr H.discount.2
  have hs := R.fixed_zero H.coord.2.le L
  have hm := (H.glb.1 ⟨_,hs,rfl⟩).trans (H.bound hs)
  rw [le_div_iff₀ hp,mul_comm] at hm
  exact ⟨mul_nonneg hp.le (H.glb.2 (by rintro _ ⟨s,hs,rfl⟩; exact H.nonneg hs)),hm⟩

def UniformBound (a K : ℝ) (V : R.State L → ℝ) :=
  ∀ s ∈ R.fixedSet L a, V s ∈ Icc 0 K ∧
    ∀ t ∈ R.fixedSet L a, |V s - V t| ≤ K * ‖s-t‖

theorem fixed_uniform (L : ℕ+) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h a β, R.FixedParams L h a β →
      R.UniformBound a K (fun s => R.fixedPV (L := L) h a β s - R.fixedInf L h a β) := by
  obtain ⟨A,hA,hl⟩ := R.fixed_lip L
  let K := max A (A * (R.LA L + R.LA L))
  have hK : A ≤ K := le_max_left _ _
  refine ⟨K,hA.trans hK,fun h a β H s hs =>
    ⟨⟨sub_nonneg.mpr (H.glb.1 ⟨s,hs,rfl⟩),?_⟩,fun t ht => ?_⟩⟩
  · rw [sub_le_comm]
    apply H.glb.2
    rintro _ ⟨t,ht,rfl⟩
    rw [sub_le_comm]
    have hn := (norm_sub_le _ _).trans (add_le_add (R.short_norm H.coord.1 hs)
      (R.short_norm H.coord.1 ht))
    rw [← H.short hs,← H.short ht]
    exact (le_abs_self _).trans ((hl _ _ _ H _ (R.short_fixed hs) _ (R.short_fixed ht)).trans
      ((mul_le_mul_of_nonneg_left hn hA).trans (le_max_right _ _)))
  · rw [sub_sub_sub_cancel_right]
    exact (hl _ _ _ H _ hs _ ht).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

end OWMR.Retail
