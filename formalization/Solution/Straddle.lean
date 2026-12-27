module

public import Solution.PositiveWindow

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

theorem straddle {X : Type*} [MetricSpace X] {f : X → ℝ} {x y : X}
    (hx : ContinuousAt f x) (hy : ContinuousAt f y) (hxy : f x ≠ f y) :
    ∃ a b δ : ℝ, min (f x) (f y) < a ∧ a < b ∧ b < max (f x) (f y) ∧ 0 < δ ∧
      ∀ u v, dist u x < δ → dist v y < δ → min (f u) (f v) < a ∧ b < max (f u) (f v) := by
  obtain ⟨a,ha,h⟩ := exists_between (min_lt_max.mpr hxy)
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have hf : ContinuousAt (fun z : X × X => f z.1) (x,y) := hx.comp continuousAt_fst
  have hg : ContinuousAt (fun z : X × X => f z.2) (x,y) := hy.comp continuousAt_snd
  have ht : ∀ᶠ z : X × X in 𝓝 (x,y), min (f z.1) (f z.2) < a ∧ b < max (f z.1) (f z.2) :=
    ((hf.min hg).eventually (eventually_lt_nhds ha)).and
      ((hf.max hg).eventually (eventually_gt_nhds hb'))
  obtain ⟨δ,hd,he⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨a,b,δ,ha,hb,hb',hd,fun u v hu hv => he (y := (u,v)) (by rw [Prod.dist_eq]; exact max_lt hu hv)⟩

theorem Control.positiveAt.pref {v : Fin (C.m+k) → R.Vec} {κ : ℝ}
    (A : C.positiveAt s k κ v) (j : Fin (C.m+k)) (hj : j.val < C.m) : v j ∈ C.U :=
  A.1 ⟨j.val,hj⟩

theorem Ready.prefix_common (H : R.Ready h C) (hs : s ∈ C.bandSet)
    {v : Fin (C.m+k) → R.Vec} {κ : ℝ} (A : C.positiveAt s k κ v) :
    (∃ x ∈ C.bandSet, κ ≤ C.q x ∧ ∀ t ∈ C.bandSet, C.after t v C.m = x) ∧
    (∀ t ∈ C.bandSet, let y := C.after t v (C.m+k)
                    κ ≤ C.q y ∧ (C.f y).2 = (C.f (C.after s v (C.m+k))).2) := by
  obtain ⟨x,hx,_,he⟩ := H.merge _ A.1
  have h₀ (t) (ht : t ∈ C.bandSet) : C.after t v C.m = x :=
    (C.after_take t v (Nat.le_add_right _ _)).trans (he t ht)
  refine ⟨⟨x,hx,by rw [← h₀ _ hs]; exact A.2.1,h₀⟩,fun t ht => ?_⟩
  dsimp only
  rw [C.after_same v ((h₀ _ ht).trans (h₀ _ hs).symm) (Nat.le_add_right _ _)]
  exact ⟨A.2.2,rfl⟩

end OWMR.Retail
