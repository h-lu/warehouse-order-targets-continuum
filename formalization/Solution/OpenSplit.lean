module

public import Solution.CapLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e b d : ℝ} {V : R.State L → ℝ} {ζ : Tail L}
  {v w : R.Vec}

structure OpenSplit (R : Retail) {L : ℕ+} (h a : ℝ) (V : R.State L → ℝ)
    (ζ : Tail L) (b : ℝ) (v : R.Vec) : Prop where
  nonneg : 0 ≤ v
  total : b ≤ ∑ i, v i
  least : ∀ w : R.Vec, 0 ≤ w → b ≤ (∑ i, w i) → R.fixedJ h a V ζ v ≤ R.fixedJ h a V ζ w

namespace OpenSplit
variable (P : R.OpenSplit h a V ζ b v)
include P

theorem eq : R.fixedJ h a V ζ v = R.fixedM h a V ζ b := by
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨v,P.nonneg,P.total,rfl⟩,?_⟩
  rintro _ ⟨w,hw,hd,rfl⟩
  exact P.least _ hw hd

theorem min : R.UncappedMin h a V ζ b v := ⟨P.nonneg,P.total,P.eq⟩

theorem bound (S : R.Detailed a e V) (hh : h ∈ R.rates) (he : 0 ≤ e)
    (hζ : ζ ∈ R.generated L a) (i : Fin R.n) : v i ≤ max b e :=
  S.component_bound hh hζ he P.nonneg (fun _ hw _ => P.least _ hw) _

theorem other (hw : R.UncappedMin h a V ζ b w) : R.OpenSplit h a V ζ b w :=
  ⟨hw.1,hw.2.1,fun _ hz ht => hw.2.2.le.trans (P.eq.ge.trans (P.least _ hz ht))⟩

theorem constrained {s : R.State L} {c : ℝ} (H : R.FixedValue h a c V)
    (hs : s ∈ R.fixedSet L a) (hz : R.tail s = ζ) (hb : R.front s = b) (hv : v ≤ s.1) :
    R.FixedMin h a c V s v := by
  have ha : R.Allowed s (v,a) := ⟨⟨⟨hb.le.trans P.total,hs.2.1⟩,hv⟩,P.nonneg⟩
  refine (H.split_iff hs ha).2.mpr (le_antisymm ?_ (H.split_iff hs ha).1)
  obtain ⟨f,_,hf⟩ := H.2.2.2.2.1
  have hf' := hf s hs
  rw [← (H.split_iff hs hf'.1).2.mp hf',hz]
  exact P.least _ hf'.1.2 (hb.ge.trans hf'.1.1.1.1)

end OpenSplit

namespace SmallOffset
variable (H : R.SmallOffset L h r e)
  (S : R.Detailed (R.edge L + e) e V) (hζ : ζ ∈ R.generated L (R.edge L + e))
include H S hζ

theorem piece_convex (i : Fin R.n) : ConvexOn ℝ (Ici 0)
    (R.piece h (R.edge L + e) e V ζ i) :=
  ((R.convex_phi i h).subset (subset_univ _) (convex_Ici _)).add
    (H.correction_convex S.toCapShape hζ i)

theorem piece_strict (i : Fin R.n) : StrictConvexOn ℝ (Icc 0 r)
    (R.piece h (R.edge L + e) e V ζ i) :=
  ((R.strict_phi i H.rate).subset (Icc_subset_Icc le_rfl (by linarith [H.rpos,H.below i]))
    (convex_Icc _ _)).add_convexOn
    ((H.correction_convex S.toCapShape hζ i).subset Icc_subset_Ici_self (convex_Icc _ _))

theorem J_convex : ConvexOn ℝ (Ici 0) (R.fixedJ h (R.edge L + e) V ζ) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy u v hu hv he
  have hc := (H.expectation_convex S.toCapShape hζ).2 hx hy hu hv he
  simp only [fixedJ,smul_eq_mul,mul_add]
  rw [add_add_add_comm]
  refine add_le_add ?_ hc
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (R.convex_phi i h).2 (mem_univ (x i)) (mem_univ (y i)) hu hv he

theorem J_strict : StrictConvexOn ℝ (Icc 0 (R.allAt r)) (R.fixedJ h (R.edge L + e) V ζ) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy u v hu hv he
  have hc := (H.expectation_convex S.toCapShape hζ).2 hx.1 hy.1 hu.le hv.le he
  simp only [fixedJ,smul_eq_mul,mul_add]
  rw [add_add_add_comm]
  refine add_lt_add_of_lt_of_le ?_ hc
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => (R.convex_phi i h).2
    (mem_univ (x i)) (mem_univ (y i)) hu.le hv.le he) ?_
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  have hr : r ≤ R.u i h := by linarith [H.rpos,H.below i]
  exact ⟨i,Finset.mem_univ _,(R.strict_phi i H.rate).2
    ⟨hx.1 i,(hx.2 i).trans hr⟩ ⟨hy.1 i,(hy.2 i).trans hr⟩ hi hu hv he⟩

end SmallOffset
end OWMR.Retail
