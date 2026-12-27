module

public import Solution.SplitLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e b : ℝ} {V : R.State L → ℝ} {ζ : Tail L}
  {l : Tail L → ℝ → R.Vec}

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (S : R.Detailed (R.edge L + e) e V)
  (E : R.Splitting h (R.edge L + e) V l)
include H S E

theorem split_cont : ContinuousOn (fun q : Tail L × ℝ => l q.1 q.2)
    (R.generated L (R.edge L + e) ×ˢ Icc 0 r) := by
  refine by_sequences fun q hq x hx hl => subseq_criterion fun k hk => ?_
  obtain ⟨v,j,hj,ht,hm⟩ := H.open_subseq S E (q := q) hq.1 (x := x ∘ k)
    (fun n => (hx _).1) (hl.comp hk)
  exact ⟨j,hj.tendsto_atTop,(H.open_unique S hq.1 hq.2.2 hm (E _ hq.1 _)) ▸ ht⟩

theorem M_cont : ContinuousOn (fun q : Tail L × ℝ => R.fixedM h (R.edge L + e) V q.1 q.2)
    (R.generated L (R.edge L + e) ×ˢ univ) := by
  refine by_sequences fun q hq x hx hl => subseq_criterion fun k hk => ?_
  obtain ⟨v,j,hj,ht,hm⟩ := H.open_subseq S E (q := q) hq.1 (x := x ∘ k)
    (fun n => (hx _).1) (hl.comp hk)
  let z := x ∘ k ∘ j
  have hz : Tendsto z atTop (𝓝 q) := hl.comp (hk.comp hj.tendsto_atTop)
  have hm' n := E (z n).1 (hx _).1 (z n).2
  have h := along (H.J_cont S.cont) (s := (q.1,v)) ⟨hq.1,hm.nonneg⟩
    (x := fun n => ((z n).1,l (z n).1 (z n).2)) (fun n => ⟨(hx _).1,(hm' n).nonneg⟩)
    (hz.fst_nhds.prodMk_nhds ht)
  refine ⟨j,hj.tendsto_atTop,?_⟩
  rw [← hm.eq]
  exact h.congr' (Eventually.of_forall fun n => (hm' n).eq)

omit E in
theorem M_convex (hζ : ζ ∈ R.generated L (R.edge L + e)) :
    ConvexOn ℝ univ (R.fixedM h (R.edge L + e) V ζ) := by
  refine ⟨convex_univ,?_⟩
  intro b _ d _ u z hu hz he
  obtain ⟨v,hv⟩ := H.open_exists S hζ b
  obtain ⟨w,hw⟩ := H.open_exists S hζ d
  obtain ⟨y,hy⟩ := H.open_exists S hζ (u • b + z • d)
  rw [← hv.eq,← hw.eq,← hy.eq]
  refine (hy.least _ ((convex_Ici (0:R.Vec)) hv.nonneg hw.nonneg hu hz he) ?_).trans
    ((H.J_convex S hζ).2 hv.nonneg hw.nonneg hu hz he)
  rw [sum_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left hv.total hu) (mul_le_mul_of_nonneg_left hw.total hz)

theorem zero_cont : ContinuousOn (fun ζ => l ζ 0) (R.generated L (R.edge L + e)) :=
  (H.split_cont S E).comp' (f := fun ζ => (ζ,0)) (s := R.generated L (R.edge L + e))
    (by fun_prop) (fun _ hx => ⟨hx,le_rfl,H.rpos.le⟩)

end SmallOffset
end OWMR.Retail
