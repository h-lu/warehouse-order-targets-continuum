module

public import Solution.CapForm

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a β r e c : ℝ} {U V : R.State L → ℝ}
  {ζ : Tail L} {v w : R.Vec}

structure CapShape (a : ℝ) (V : R.State L → ℝ) : Prop where
  cont : ContinuousOn V (R.fixedSet L a)
  convex : ConvexOn ℝ (R.fixedSet L a) V
  anti : ∀ s ∈ R.fixedSet L a, ∀ t ∈ R.fixedSet L a, s.2 = t.2 → s.1 ≤ t.1 → V t ≤ V s

theorem iter_shape (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0) (hβ : 0 ≤ β) (n : ℕ) :
    R.CapShape a (R.fixedIter (L := L) h a β n) :=
  ⟨R.fixed_cont h β ha.2.le n,R.fixed_iter_convex h ha hβ n,fun _ hs _ ht he hr =>
    R.fixed_trim hh ha hβ n hs ht he.symm (fun i => (min_le_left _ _).trans (hr i))⟩

theorem FixedValue.shape {R : Retail} {V : R.State L → ℝ}
    (H : R.FixedValue h a c V) (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0) :
    R.CapShape a V := by
  obtain ⟨_,G⟩ := H.1.recover hh ha
  exact ⟨H.cont,H.2.2.1,fun _ hs _ ht he hr =>
    G.trim hs ht he.symm (fun i => (min_le_left _ _).trans (hr i))⟩

theorem CapShape.scale {R : Retail} {V : R.State L → ℝ} (H : R.CapShape a V)
    (hβ : 0 ≤ β) : R.CapShape a (β • V) :=
  ⟨continuousOn_const.mul H.cont,H.convex.smul hβ,fun _ hs _ ht he hr =>
    mul_le_mul_of_nonneg_left (H.anti _ hs _ ht he hr) hβ⟩

theorem fixedNext_fst (a : ℝ) (ζ : Tail L) (v D : R.Vec) : (R.fixedNext a ζ v D).1 = v+D := rfl

theorem fixedNext_snd (a : ℝ) (ζ : Tail L) (v w D : R.Vec) :
    (R.fixedNext a ζ v D).2 = (R.fixedNext a ζ w D).2 := rfl

@[fun_prop] theorem cont_fixedNext (a : ℝ) :
    Continuous (fun q : (Tail L × R.Vec) × R.Vec => R.fixedNext a q.1.1 q.1.2 q.2) :=
  R.cont_nextState.comp (((R.cont_assemble.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_fst.fst))).prodMk
      (continuous_fst.snd.prodMk continuous_const)).prodMk continuous_snd)

theorem next_mix_fixed (a : ℝ) (ζ : Tail L) (x y D : R.Vec) {u v : ℝ} (he : u + v = 1) :
    R.fixedNext a ζ (u • x + v • y) D =
      u • R.fixedNext a ζ x D + v • R.fixedNext a ζ y D := by
  let s := R.assemble 0 0 ζ
  have hs : u • s + v • s = s := by rw [← add_smul,he,one_smul]
  have hx : u • (x,a) + v • (y,a) = (u • x + v • y,a) := by
    refine Prod.ext rfl ?_
    change u • a + v • a = a
    rw [← add_smul,he,one_smul]
  simpa only [hs,hx,s,fixedNext] using R.mix_next s s (x,a) (y,a) he D

theorem cont_scaled (β a : ℝ) (V : R.State L → ℝ) (ζ : Tail L) (v : R.Vec) :
    R.continuation a (β • V) ζ v = β * R.continuation a V ζ v := by
  simp [continuation,integral_const_mul]

theorem ByCaps.scale {R : Retail} {V : R.State L → ℝ} (H : R.ByCaps a e V)
    (β : ℝ) : R.ByCaps a e (β • V) := by
  refine ⟨fun ζ hζ => ?_,fun ζ hζ i x hx => ?_⟩
  · simpa only [funext (R.cont_scaled β a V ζ)] using (H.form _ hζ).scale β
  · rw [R.cont_scaled,R.cont_scaled,H.dormant _ hζ _ _ hx]

end OWMR.Retail
