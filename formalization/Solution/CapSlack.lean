module

public import Solution.CapStage

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a e r : ℝ} {V U : R.State L → ℝ}
  {ζ : Tail L} {D : R.Vec}

namespace SmallOffset
variable (H : R.SmallOffset L h r e)
include H

theorem piece_cont (hc : ContinuousOn V (R.fixedSet L (R.edge L + e))) (i : Fin R.n) :
    ContinuousOn (fun q : Tail L × ℝ => R.piece h (R.edge L + e) e V q.1 i q.2)
      (R.generated L (R.edge L + e) ×ˢ Ici 0) :=
  (((R.diff_phi i h).continuous.comp continuous_snd).continuousOn).add (H.correction_cont hc i)

theorem piece_at (hc : ContinuousOn V (R.fixedSet L (R.edge L + e)))
    (hζ : ζ ∈ R.generated L (R.edge L + e)) (i : Fin R.n) :
    ContinuousOn (R.piece h (R.edge L + e) e V ζ i) (Ici 0) :=
  (H.piece_cont hc i).comp' (f := fun x : ℝ => (ζ,x)) (by fun_prop)
    (s := Ici 0) (fun _ hx => ⟨hζ,hx⟩)

theorem piece_min (S : R.Detailed (R.edge L + e) e V) (hζ : ζ ∈ R.generated L (R.edge L + e))
    (i : Fin R.n) (d : ℝ) (hd : 0 ≤ d) :
    ∃ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d,
      R.piece h (R.edge L + e) e V ζ i x ≤ R.piece h (R.edge L + e) e V ζ i y :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd)
    ((H.piece_at S.cont hζ i).mono Icc_subset_Ici_self) |>.imp fun _ hx => ⟨hx.1,fun _ hy => hx.2 hy⟩

end SmallOffset

theorem CapForm.of_sum (he : 0 ≤ e) {f : R.Vec → ℝ} {g : Fin R.n → ℝ → ℝ}
    {C : ℝ} (hs : ∀ v, 0 ≤ v → f v = C + ∑ i, g i (v i))
    (hf : ∀ i x, e ≤ x → f (R.atOne e i x) = f (R.allAt e)) : R.CapForm e f := by
  refine ⟨fun v hv => ?_,hf⟩
  rw [hs _ hv,hs _ (R.all_nonneg he),add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs _ (R.one_nonneg he i (hv i)),add_sub_add_left_eq_sub,atOne,R.sum_update]

theorem FStep.slack_form (P : R.FStep h a 1 U V) (S : R.Detailed a e V) (he : 0 ≤ e)
    (hd : D ∈ R.box)
    (hx : ∀ v, 0 ≤ v → R.fixedNext a ζ v D ∈ R.fixedSet L a)
    (hb : R.front (R.fixedNext a ζ 0 D) ≤ 0)
    (hf : ∀ i x, e ≤ x → U (R.fixedNext a ζ (R.atOne e i x) D) =
      U (R.fixedNext a ζ (R.allAt e) D))
    (hm : ∀ i : Fin R.n, ∀ d : ℝ, 0 ≤ d → ∃ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d,
      R.piece h a e V (R.tail (R.fixedNext a ζ 0 D)) i x ≤
      R.piece h a e V (R.tail (R.fixedNext a ζ 0 D)) i y)
    (ht : R.tail (R.fixedNext a ζ 0 D) ∈ R.generated L a) :
    R.CapForm e (fun v => U (R.fixedNext a ζ v D)) := by
  let Z := R.tail (R.fixedNext a ζ 0 D)
  let b := R.front (R.fixedNext a ζ 0 D)
  choose! x hm₁ hm₂ using hm
  let C := R.refCost h - h*b + R.continuation a V Z (R.allAt e)
  let g := fun i y => R.piece h a e V Z i (x i (y + D i))
  refine CapForm.of_sum he (C := C) (g := g) (fun v hv => ?_) hf
  let y := fun i => x i (v i + D i)
  have hy (i) : y i ∈ Icc 0 (v i + D i) := hm₁ i _ (add_nonneg (hv i) (hd.1 i))
  have hn : 0 ≤ y := fun i => (hy i).1
  have ha : R.Allowed (R.fixedNext a ζ v D) (y,a) :=
    ⟨⟨⟨hb.trans (R.sum_nonneg hn),(hx v hv).2.1⟩,fun i => (hy i).2⟩,hn⟩
  have heq := P.attains (hx v hv) ha (fun w hw => by
    change R.fixedJ h a V Z y ≤ R.fixedJ h a V Z w
    rw [S.sum _ ht hn,S.sum _ ht hw.2]
    exact add_le_add_right (Finset.sum_le_sum fun i _ => hm₂ i _
      (add_nonneg (hv i) (hd.1 i)) (w i) ⟨hw.2 i,hw.1.2 i⟩) _)
  rw [heq]
  change R.refCost h - h*b + R.fixedJ h a V Z y = _
  rw [S.sum _ ht hn,← add_assoc]

end OWMR.Retail
