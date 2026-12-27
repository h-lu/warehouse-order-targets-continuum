module

public import Solution.MissingGap

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B w : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}
  {f : R.State L → R.Vec} {s : R.State L} {D : ℕ → R.Vec} {u : R.Vec}

namespace CapProblem
variable (P : R.CapProblem h r e c V t l)
include P

theorem positive_slope (hz : ζ ∈ R.generated L (R.edge L + e)) (ht : (∑ i, t ζ i) < b)
    (hr : b < r) (hd : DifferentiableAt ℝ (R.fixedM h (R.edge L + e) V ζ) b) :
    0 < deriv (R.fixedM h (R.edge L + e) V ζ) b := by
  have H := P.offset
  have Q := P.base hz le_rfl
  have hb : b ∈ Icc 0 r := ⟨Q.total.trans ht.le,hr.le⟩
  have A := P.opt hz hb
  let M := R.fixedM h (R.edge L + e) V ζ
  have hu : M (∑ i, t ζ i) < M b := by
    refine (P.M_mono hz ht.le).lt_of_ne fun he => ?_
    have h₀ : M (∑ i, t ζ i) ≤ M 0 := by
      have h := ((P.splits.2.2 _ hz).2.1 _).2 (t ζ) Q.nonneg le_rfl
      exact h.trans Q.eq.le
    have h₁ := le_antisymm (he.ge.trans h₀) (P.M_mono hz hb.1)
    have hf := H.open_unique P.details hz H.rpos.le Q
      (Q.other ⟨A.nonneg,R.sum_nonneg A.nonneg,A.eq.trans h₁⟩)
    exact ht.not_ge (hf.symm ▸ A.total)
  refine lt_of_lt_of_le ?_ ((H.M_convex P.details hz).slope_le_deriv (mem_univ _) (mem_univ _) ht hd)
  rw [slope_def_field]
  exact div_pos (sub_pos.mpr hu) (sub_pos.mpr ht)

theorem low_cap (F : R.FixedSelector h (R.edge L + e) c V f)
    (hs : s ∈ R.fixedSet L (R.edge L + e)) (hu : u ∈ R.box)
    (hx : (∑ i, u i) < R.total - R.d - e) (hD : ∀ k, D k ∈ R.box) (i : Fin R.n) :
    let a := R.edge L + e
    (R.atReceipt a f s u D).1 i ≤
      t (R.wordTail L a 0 (by decide) (fun j => D j.val)) i + D ((L:ℕ)-1) i := by
  intro a
  let x := R.fixedWalk a f (R.beforeOrder a f s u) D ((L:ℕ)-1)
  have A : R.Arrived a e x := P.offset.arrivals F hs hu hD _
  have hb : R.front x < 0 := by
    have hm := Finset.sum_le_sum (s := Finset.range ((L:ℕ)-1)) (fun k _ => R.sum_le_total (hD k))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_sub L.pos,Nat.cast_one] at hm
    unfold x
    rw [R.pre_front]
    unfold a edge
    linarith
  have he : R.tail x = R.wordTail L a 0 (by decide) (fun j => D j.val) := R.pre_tail _ _ _ _
  have hv := (P.splits.2.2 _ A.generated).2.2.2.2 x A.mem rfl hb _ (F.2 _ A.mem) i
  rw [R.receipt_fst,Pi.add_apply,← he]
  exact add_le_add_left (hv.le.trans (min_le_left _ _)) _

end CapProblem
end OWMR.Retail
