module

public import Solution.OpenSplit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e b d : ℝ} {V : R.State L → ℝ} {ζ : Tail L}
  {v w : R.Vec}

theorem sum_mix (v w : R.Vec) (u z : ℝ) :
    (∑ i, (u • v + z • w) i) = u * (∑ i, v i) + z * (∑ i, w i) := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem total_convex (R : Retail) (b : ℝ) : Convex ℝ {x : R.Vec | b ≤ ∑ i, x i} := by
  intro x hx y hy u v hu hv he
  change b ≤ ∑ i, _
  rw [sum_mix]
  exact (show b = u*b + v*b by rw [← add_mul,he,one_mul]).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv))

theorem clipped_sum (hb : b ≤ ∑ i, v i) (hv : 0 ≤ v) (he : 0 ≤ e) :
    b ≤ ∑ i, min (v i) (max b e) := by
  by_cases hl : ∀ i, v i ≤ max b e
  · simpa only [min_eq_left (hl _)]
  push Not at hl
  obtain ⟨i,hi⟩ := hl
  exact ((le_max_left _ _).trans (min_eq_right hi.le).ge).trans
    (Finset.single_le_sum (f := fun j => min (v j) (max b e)) (fun j _ =>
      le_min (hv j) (he.trans (le_max_right _ _))) (Finset.mem_univ i))

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (S : R.Detailed (R.edge L + e) e V)

theorem J_cont (H : R.SmallOffset L h r e) (hc : ContinuousOn V (R.fixedSet L (R.edge L + e))) :
    ContinuousOn (fun q : Tail L × R.Vec => R.fixedJ h (R.edge L + e) V q.1 q.2)
      (R.generated L (R.edge L + e) ×ˢ Ici 0) :=
  ContinuousOn.add (by fun_prop) (H.cont_expectation hc)

variable (hζ : ζ ∈ R.generated L (R.edge L + e))
include H S hζ

theorem open_exists (b : ℝ) :
    ∃ v, R.OpenSplit h (R.edge L + e) V ζ b v := by
  let C := max b e
  have hc := H.nonneg.trans (le_max_right b e)
  let X := Icc 0 (R.allAt C) ∩ {v : R.Vec | b ≤ ∑ i, v i}
  have hX : IsCompact X := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hn : X.Nonempty := by
    let i : Fin R.n := ⟨0,by have := R.two; omega⟩
    refine ⟨R.allAt C,⟨R.all_nonneg hc,le_rfl⟩,?_⟩
    exact (le_max_left b e).trans (Finset.single_le_sum (f := R.allAt C) (fun _ _ => hc)
      (Finset.mem_univ i))
  have hf : ContinuousOn (R.fixedJ h (R.edge L + e) V ζ) X :=
    (H.J_cont S.cont).comp' (f := fun v : R.Vec => (ζ,v)) (s := X) (by fun_prop)
      (fun _ hv => ⟨hζ,hv.1.1⟩)
  obtain ⟨v,hv,hm⟩ := hX.exists_isMinOn hn hf
  refine ⟨v,hv.1.1,hv.2,fun w hw hb => ?_⟩
  let y : R.Vec := fun i => min (w i) C
  have hy : 0 ≤ y := fun i => le_min (hw i) hc
  have h' : y ∈ X := ⟨⟨hy,fun _ => min_le_right _ _⟩,clipped_sum hb hw H.nonneg⟩
  refine le_trans (hm h') ?_
  rw [S.sum _ hζ hy,S.sum _ hζ hw]
  refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
  unfold y
  rcases le_total (w i) C with hl|hl
  · rw [min_eq_left hl]
  · rw [min_eq_right hl]
    exact (S.increasing H.rate hζ H.nonneg i).monotoneOn (le_max_right b e)
      ((le_max_right b e).trans hl) hl

theorem open_unique (hb : b ≤ r)
    (P : R.OpenSplit h (R.edge L + e) V ζ b v)
    (Q : R.OpenSplit h (R.edge L + e) V ζ b w) : v = w := by
  have hc := (H.J_strict S hζ).subset inter_subset_left
    ((convex_Icc _ _).inter (R.total_convex b))
  exact hc.eq_of_isMinOn (fun _ hx => P.least _ hx.1.1 hx.2) (fun _ hx => Q.least _ hx.1.1 hx.2)
    ⟨⟨P.nonneg,fun i => (P.bound S H.rate H.nonneg hζ i).trans (max_le hb H.lt.le)⟩,P.total⟩
    ⟨⟨Q.nonneg,fun i => (Q.bound S H.rate H.nonneg hζ i).trans (max_le hb H.lt.le)⟩,Q.total⟩

end SmallOffset
end OWMR.Retail
