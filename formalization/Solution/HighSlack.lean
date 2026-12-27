module

public import Solution.StrictInput

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {D : R.Vec} {i : Fin R.n} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

def benchmark (R : Retail) (L : ℕ+) (h a e : ℝ) (l : Tail L → ℝ → R.Vec) :=
  if (L:ℕ) = 1 then l (R.highTail L a) e else R.staticSplit h e

namespace CapProblem
variable (H : R.CapProblem h r e c V t l)
include H

theorem small_reference (hz : ζ ∈ R.generated L (R.edge L + e)) (hb : b < r)
    (hf : 2 ≤ (L:ℕ) → R.Dormant (R.edge L + e) e ζ) (i : Fin R.n) :
    ∃ w, R.OpenSplit h (R.edge L + e) V ζ b w ∧
      w i - R.benchmark L h (R.edge L + e) e l i ≤ max (b-e) 0 := by
  have he := H.offset.nonneg
  have hl : e ∈ Icc 0 r := ⟨he,H.offset.lt.le⟩
  rw [benchmark]
  split
  next h₁ =>
    have hm : max b 0 ∈ Icc 0 r := ⟨le_max_right _ _,max_le hb.le H.offset.rpos.le⟩
    have P := H.opt hz hm
    refine ⟨_,⟨P.nonneg,(le_max_left _ _).trans P.total,
      fun _ hv hy => P.least _ hv (max_le hy (R.sum_nonneg hv))⟩,?_⟩
    rw [unit_tail h₁ (R.highTail L (R.edge L + e)) ζ]
    exact (H.diff hz hm hl i).trans (by grind)
  next h₁ =>
    have h₂ : 2 ≤ (L:ℕ) := by have := L.pos; omega
    have hu : b ≤ R.d + e := by linarith [H.offset.small,H.offset.rpos]
    exact ⟨_,H.static_opt hz hu (.inr (hf h₂)),H.offset.static_rise hu _⟩

theorem slack_one (hd : R.InteriorDay D) (i : Fin R.n)
    (hbad : R.benchmark L h (R.edge L + e) e l i ≤ t (R.highTail L (R.edge L + e)) i) :
    let a := R.edge L + e
    let Z := R.highTail L a
    let x := R.fixedNext a Z 0 D
    ∃ w, R.OpenSplit h a V (R.tail x) (R.front x) w ∧
      w i < t Z i + D i ∧ ∀ j, w j ≤ e + D j := by
  intro a Z x
  have hz : Z ∈ R.generated L a := R.high_generated _ _
  have ht : R.tail x ∈ R.generated L a := SmallOffset.renew hz 0 hd.mem
  have hb : R.front x = R.d + e - (R.total - ∑ k, D k) := by
    unfold x Z a
    rw [R.high_front,edge,LA]
    ring
  have hv : R.front x ≤ R.d + e := hb.le.trans (sub_le_self _
    (sub_nonneg.mpr (R.sum_le_total hd.mem)))
  have hn := (H.min hz i).1.1
  have he := H.offset.nonneg
  rcases le_or_gt r (R.front x) with hl|hl
  · have hu (j) := (H.offset.large ⟨hl,hv⟩ j).2.trans_le
      (sub_le_iff_le_add.mpr (SmallOffset.cap_le hz 0 hd.mem j))
    exact ⟨_,H.static_opt ht hv (.inl hl),(hu i).trans_le (le_add_of_nonneg_left hn),
      fun j => (hu j).le.trans (le_add_of_nonneg_left he)⟩
  have hg := R.high_loss hb H.offset.small H.offset.rpos hl
  obtain ⟨w,P,hw⟩ := H.small_reference ht hl (fun h => tail_dormant h hz hd.mem hg) i
  have hD : R.front x < e + D i := hd.strict_cap hz i 0
  have hl' : max (R.front x - e) 0 < D i := max_lt (by linarith) (hd i).1
  refine ⟨w,P,?_,fun j => (P.bound H.details H.offset.rate he ht j).trans
    (max_le (hd.strict_cap hz j 0).le (le_add_of_nonneg_right (hd j).1.le))⟩
  change w i < t (R.highTail L (R.edge L + e)) i + D i
  linarith

end CapProblem
end OWMR.Retail
