module

public import Solution.SplitOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e c b : ℝ} {V : R.State L → ℝ} {ζ : Tail L}
  {v w : R.Vec} {s : R.State L} {i : Fin R.n}

def Individual (R : Retail) {L : ℕ+} (h a e : ℝ) (V : R.State L → ℝ)
    (ζ : Tail L) (v : R.Vec) :=
  ∀ i, v i ∈ Icc 0 e ∧ ∀ x ≥ 0,
    R.piece h a e V ζ i (v i) ≤ R.piece h a e V ζ i x ∧
      (R.piece h a e V ζ i x = R.piece h a e V ζ i (v i) → x = v i)

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (S : R.Detailed (R.edge L + e) e V)
  (hζ : ζ ∈ R.generated L (R.edge L + e))
include H S hζ

theorem individual (P : R.OpenSplit h (R.edge L + e) V ζ 0 v) :
    R.Individual h (R.edge L + e) e V ζ v := by
  intro i
  refine ⟨⟨P.nonneg i,(P.bound S H.rate H.nonneg hζ i).trans (max_le H.nonneg le_rfl)⟩,
    fun x hx => ?_⟩
  have hu := R.update_nonneg P.nonneg i hx
  have hl := P.least _ hu (R.sum_nonneg hu)
  have he := S.update h hζ P.nonneg i hx
  refine ⟨sub_nonneg.mp (he ▸ sub_nonneg.mpr hl),fun he' => ?_⟩
  have heq := sub_eq_zero.mp (he.trans (sub_eq_zero.mpr he'))
  have hf := H.open_unique S hζ H.rpos.le
    (P.other ⟨hu,R.sum_nonneg hu,heq.trans P.eq⟩) P
  simpa using congrFun hf i

theorem open_lip (hx : b ∈ Icc 0 r) {d : ℝ} (hy : d ∈ Icc 0 r)
    (P : R.OpenSplit h (R.edge L + e) V ζ b v)
    (Q : R.OpenSplit h (R.edge L + e) V ζ d w) (hbd : b ≤ d) (i : Fin R.n) :
    |v i - w i| ≤ |b-d| := by
  have hm := H.open_mono S hζ hbd hy.2 P Q
  obtain ⟨z,hz⟩ := H.open_exists S hζ 0
  have hu := Finset.single_le_sum (s := Finset.univ) (f := fun j => w j - v j)
    (fun j _ => sub_nonneg.mpr (hm j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,H.open_sum S hζ hy hz Q,H.open_sum S hζ hx hz P] at hu
  rw [abs_of_nonpos (sub_nonpos.mpr (hm i)),neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hbd),neg_sub]
  exact hu.trans (by grind)

theorem slack_min (G : R.FixedValue h (R.edge L + e) c V) (hs : s ∈ R.fixedSet L (R.edge L + e))
    (hz : R.tail s = ζ) (hb : R.front s ≤ 0)
    (hv : R.FixedMin h (R.edge L + e) c V s v)
    (hw : R.Individual h (R.edge L + e) e V ζ w) (i : Fin R.n) :
    v i = min (w i) (s.1 i) := by
  have hm (x : ℝ) (hx : 0 ≤ x) (hl : x ≤ s.1 i) :
      R.piece h (R.edge L + e) e V ζ i (v i) ≤ R.piece h (R.edge L + e) e V ζ i x := by
    have ht := R.update_nonneg hv.1.2 i hx
    have hu : Function.update v i x ≤ s.1 := by
      intro j
      rcases eq_or_ne j i with rfl|hj
      · simpa
      · rw [Function.update_of_ne hj]; exact hv.1.1.2 j
    have ha : R.Allowed s (Function.update v i x,R.edge L + e) :=
      ⟨⟨⟨hb.trans (R.sum_nonneg ht),hs.2.1⟩,hu⟩,ht⟩
    have hh := ((G.split_iff hs hv.1).2.mp hv).le.trans (G.split_iff hs ha).1
    rw [hz] at hh
    exact sub_nonneg.mp ((S.update _ hζ hv.1.2 i hx) ▸ sub_nonneg.mpr hh)
  have hi := hv.1.1.2 i
  have hn := hv.1.2 i
  rcases le_or_gt (w i) (s.1 i) with hl|hl
  · rw [min_eq_left hl]
    exact ((hw i).2 _ hn).2 (le_antisymm (hm _ (hw i).1.1 hl) ((hw i).2 _ hn).1)
  rw [min_eq_right hl.le]
  by_contra he
  have hu := hs.1.2 i
  have ht := ((hw i).2 _ hu).1.lt_of_ne (fun hh => hl.ne (((hw i).2 _ hu).2 hh.symm))
  have hc := (H.piece_convex S hζ i).strictAntiOn (hw i).1.1 hl ht
  exact (hm _ hu le_rfl).not_gt (hc ⟨hn,hi⟩ ⟨hu,le_rfl⟩ (hi.lt_of_ne he))

end SmallOffset
end OWMR.Retail
