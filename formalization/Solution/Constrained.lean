module

public import Solution.Room

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r a e c b d : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B x : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

structure BoxSplit (R : Retail) {L : ℕ+} (h a : ℝ) (V : R.State L → ℝ) (ζ : Tail L)
    (B : R.Vec) (b : ℝ) (v : R.Vec) : Prop where
  mem : v ∈ Icc 0 B
  total : b ≤ ∑ i, v i
  least : ∀ w ∈ Icc 0 B, b ≤ (∑ i, w i) → R.fixedJ h a V ζ v ≤ R.fixedJ h a V ζ w

theorem BoxSplit.eq (P : R.BoxSplit h a V ζ B b x) :
    R.fixedW h a V ζ B b = R.fixedJ h a V ζ x := by
  apply IsLeast.csInf_eq
  refine ⟨⟨x,P.mem.1,P.mem.2,P.total,rfl⟩,?_⟩
  rintro _ ⟨w,hw,hw',hd,rfl⟩
  exact P.least _ ⟨hw,hw'⟩ hd

theorem OpenSplit.fits (P : R.OpenSplit h a V ζ b x) (hx : x ≤ B) :
    R.fixedW h a V ζ B b = R.fixedM h a V ζ b :=
  (BoxSplit.eq (B := B) (x := x)
    ⟨⟨P.nonneg,hx⟩,P.total,fun _ hw => P.least _ hw.1⟩).trans P.eq

namespace CapProblem
variable (H : R.CapProblem h r e c V t l) (hz : ζ ∈ R.generated L (R.edge L + e))
include H hz

theorem box_exists (hB : 0 ≤ B) (hb : b ≤ ∑ i, B i) :
    ∃ v, R.BoxSplit h (R.edge L + e) V ζ B b v := by
  let X := Icc 0 B ∩ {v : R.Vec | b ≤ ∑ i, v i}
  have hX : IsCompact X := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hn : X.Nonempty := ⟨B,⟨hB,le_rfl⟩,hb⟩
  have hf : ContinuousOn (R.fixedJ h (R.edge L + e) V ζ) X :=
    (H.offset.J_cont H.value.cont).comp' (f := fun v : R.Vec => (ζ,v)) (s := X) (by fun_prop)
      (fun _ hv => ⟨hz,hv.1.1⟩)
  obtain ⟨v,hv,hm⟩ := hX.exists_isMinOn hn hf
  exact ⟨v,hv.1,hv.2,fun _ hw ht => hm ⟨hw,ht⟩⟩

theorem W_convex (hB : 0 ≤ B) :
    ConvexOn ℝ (Iic (∑ i, B i)) (R.fixedW h (R.edge L + e) V ζ B) := by
  refine ⟨convex_Iic _,?_⟩
  intro b hb d hd u z hu hz' he
  obtain ⟨v,hv⟩ := H.box_exists hz hB (b := b) hb
  obtain ⟨w,hw⟩ := H.box_exists hz hB (b := d) hd
  obtain ⟨y,hy⟩ := H.box_exists hz hB (b := u • b + z • d)
    ((convex_Iic _) hb hd hu hz' he)
  rw [hv.eq,hw.eq,hy.eq]
  refine (hy.least _ ((convex_Icc _ _) hv.mem hw.mem hu hz' he) ?_).trans
    ((H.offset.J_convex H.details hz).2 hv.mem.1 hw.mem.1 hu hz' he)
  rw [sum_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left hv.total hu) (mul_le_mul_of_nonneg_left hw.total hz')

theorem M_mono : Monotone (R.fixedM h (R.edge L + e) V ζ) := by
  intro x y hxy
  obtain ⟨v,hv⟩ := H.offset.open_exists H.details hz x
  obtain ⟨w,hw⟩ := H.offset.open_exists H.details hz y
  rw [← hv.eq,← hw.eq]
  exact hv.least _ hw.nonneg (hxy.trans hw.total)

theorem W_mono (hB : 0 ≤ B) (hbd : b ≤ d) (hd : d ≤ ∑ i, B i) :
    R.fixedW h (R.edge L + e) V ζ B b ≤ R.fixedW h (R.edge L + e) V ζ B d := by
  obtain ⟨v,hv⟩ := H.box_exists hz hB (hbd.trans hd)
  obtain ⟨w,hw⟩ := H.box_exists hz hB hd
  rw [hv.eq,hw.eq]
  exact hv.least _ hw.mem (hbd.trans hw.total)

theorem W_slope (hB : 0 ≤ B) (hbd : d < b) (hb : b < ∑ i, B i) :
    (R.fixedW h (R.edge L + e) V ζ B b - R.fixedW h (R.edge L + e) V ζ B d)/(b-d) ≤
    derivWithin (R.fixedW h (R.edge L + e) V ζ B) (Iio b) b := by
  rw [← slope_def_field]
  exact (H.W_convex hz hB).slope_le_leftDeriv_of_mem_interior (hbd.le.trans hb.le)
    (by rwa [interior_Iic]) hbd

end CapProblem
end OWMR.Retail
