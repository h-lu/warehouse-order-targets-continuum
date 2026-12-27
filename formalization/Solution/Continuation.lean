module

public import Solution.CapShape

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {v w : R.Vec}

namespace SmallOffset
variable (H : R.SmallOffset L h r e)
include H

theorem cont_expectation (hc : ContinuousOn V (R.fixedSet L (R.edge L + e))) :
    ContinuousOn (fun q : Tail L × R.Vec => R.continuation (R.edge L + e) V q.1 q.2)
      (R.generated L (R.edge L + e) ×ˢ Ici 0) :=
  R.day_continuous (f := fun q : (Tail L × R.Vec) × R.Vec =>
    V (R.fixedNext (R.edge L + e) q.1.1 q.1.2 q.2))
    (hc.comp' (R.cont_fixedNext _).continuousOn (fun _ hx => H.successor hx.1.1 hx.1.2 hx.2))

theorem expectation_int (hc : ContinuousOn V (R.fixedSet L (R.edge L + e)))
    (hζ : ζ ∈ R.generated L (R.edge L + e)) (hv : 0 ≤ v) :
    Integrable (fun D => V (R.fixedNext (R.edge L + e) ζ v D)) R.day :=
  R.integrable_on_day (hc.comp' ((R.cont_fixedNext _).comp
    (continuous_const (y := (ζ,v)) |>.prodMk continuous_id)).continuousOn
      (fun _ hd => H.successor hζ hv hd))

theorem expectation_anti (S : R.CapShape (R.edge L + e) V)
    (hζ : ζ ∈ R.generated L (R.edge L + e)) (hv : 0 ≤ v) (hle : v ≤ w) :
    R.continuation (R.edge L + e) V ζ w ≤ R.continuation (R.edge L + e) V ζ v :=
  integral_mono_ae (H.expectation_int S.cont hζ (hv.trans hle)) (H.expectation_int S.cont hζ hv)
    (R.day_ae.mono fun D hd => S.anti _ (H.successor hζ hv hd) _
      (H.successor hζ (hv.trans hle) hd) rfl (add_le_add_left hle D))

theorem expectation_convex (S : R.CapShape (R.edge L + e) V)
    (hζ : ζ ∈ R.generated L (R.edge L + e)) :
    ConvexOn ℝ (Ici 0) (R.continuation (R.edge L + e) V ζ) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv he
  have h₁ := H.expectation_int S.cont hζ (v := x) hx
  have h₂ := H.expectation_int S.cont hζ (v := y) hy
  have h₃ := H.expectation_int S.cont hζ (v := u • x + v • y)
    ((convex_Ici (0:R.Vec)) hx hy hu hv he)
  simp only [smul_eq_mul,continuation]
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₁.const_mul u) (h₂.const_mul v)]
  refine integral_mono_ae h₃ ((h₁.const_mul u).add (h₂.const_mul v)) ?_
  filter_upwards [R.day_ae] with D hd
  rw [R.next_mix_fixed _ _ _ _ _ he]
  exact S.convex.2 (H.successor hζ (v := x) hx hd) (H.successor hζ (v := y) hy hd) hu hv he

theorem correction_cont (hc : ContinuousOn V (R.fixedSet L (R.edge L + e))) (i : Fin R.n) :
    ContinuousOn (fun q : Tail L × ℝ => R.correction (R.edge L + e) e V q.1 i q.2)
      (R.generated L (R.edge L + e) ×ˢ Ici 0) := by
  have he := H.cont_expectation hc
  exact (he.comp' (f := fun q : Tail L × ℝ => (q.1,R.atOne e i q.2)) (by fun_prop)
    (fun _ (hx : _ ∈ R.generated L (R.edge L + e) ×ˢ Ici (0:ℝ)) => ⟨hx.1,R.one_nonneg H.nonneg _ hx.2⟩)).sub
      (he.comp' (f := fun q : Tail L × ℝ => (q.1,R.allAt e)) (by fun_prop)
        (fun _ (hx : _ ∈ R.generated L (R.edge L + e) ×ˢ Ici (0:ℝ)) => ⟨hx.1,R.all_nonneg H.nonneg⟩))

theorem correction_convex (S : R.CapShape (R.edge L + e) V)
    (hζ : ζ ∈ R.generated L (R.edge L + e)) (i : Fin R.n) :
    ConvexOn ℝ (Ici 0) (R.correction (R.edge L + e) e V ζ i) := by
  refine ConvexOn.sub (f := fun x => R.continuation (R.edge L + e) V ζ (R.atOne e i x))
    (g := fun _ => R.continuation (R.edge L + e) V ζ (R.allAt e)) ?_
    (concaveOn_const _ (convex_Ici _))
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv he
  have hm : R.atOne e i (u • x + v • y) = u • R.atOne e i x + v • R.atOne e i y := by
    ext j
    rcases eq_or_ne j i with rfl|hj
    · simp
    · simp only [R.atOne_other hj,Pi.add_apply,Pi.smul_apply,← add_smul,he,one_smul]
  dsimp only
  rw [hm]
  exact (H.expectation_convex S hζ).2 (R.one_nonneg H.nonneg i (x := x) hx)
    (R.one_nonneg H.nonneg i (x := y) hy) hu hv he

theorem correction_anti (S : R.CapShape (R.edge L + e) V)
    (hζ : ζ ∈ R.generated L (R.edge L + e)) (i : Fin R.n) :
    AntitoneOn (R.correction (R.edge L + e) e V ζ i) (Ici 0) :=
  fun _ hx _ _ hxy => sub_le_sub (H.expectation_anti S hζ
    (R.one_nonneg H.nonneg i hx) (R.one_mono e i hxy)) le_rfl

end SmallOffset
end OWMR.Retail
