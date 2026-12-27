module

public import Solution.PassVariation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a h c : ℝ} {W : R.State L → ℝ}

def frontRange (a : ℝ) (r : R.Vec) (ζ : Tail L) :=
  {b | R.assemble r b ζ ∈ R.fixedSet L a}

theorem assemble_mix (r : R.Vec) (ζ : Tail L) (b d : ℝ) {u v : ℝ} (he : u + v = 1) :
    R.assemble r (u • b + v • d) ζ =
      u • R.assemble r b ζ + v • R.assemble r d ζ := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change r = u • r + v • r
    rw [← add_smul,he,one_smul]
  · change (R.assemble r (u • b + v • d) ζ).2 i = u • (R.assemble r b ζ).2 i + v • (R.assemble r d ζ).2 i
    rcases slot_cases i with rfl|⟨j,rfl⟩
    · exact (R.front_assemble r _ ζ).trans (by
        change _ = u • R.front _ + v • R.front _
        simp only [front_assemble])
    · simp only [assemble_later,← add_smul,he,one_smul]

theorem front_convex (a : ℝ) (r : R.Vec) (ζ : Tail L) :
    Convex ℝ (R.frontRange a r ζ) := by
  intro b hb d hd u v hu hv he
  change R.assemble r (u • b + v • d) ζ ∈ R.fixedSet L a
  rw [R.assemble_mix _ _ _ _ he]
  exact R.fixed_convex _ _ hb hd hu hv he

theorem FixedValue.w_convex {R : Retail} {W : R.State L → ℝ}
    (H : R.FixedValue h a c W) (r : R.Vec) (ζ : Tail L) :
    ConvexOn ℝ (R.frontRange a r ζ) (R.fixedW h a W ζ r) := by
  have he (b) (hb : b ∈ R.frontRange a r ζ) :
      R.fixedW h a W ζ r b = c + W (R.assemble r b ζ) - R.refCost h + h*b := by
    have he := H.identity (s := R.assemble r b ζ) hb
    rw [tail_assemble,front_assemble] at he
    exact he
  have hc := R.front_convex a r ζ
  refine ⟨hc,?_⟩
  intro b hb d hd u v hu hv hx
  rw [he _ (hc hb hd hu hv hx),he b hb,he d hd,R.assemble_mix _ _ _ _ hx]
  have hl := H.2.2.1.2 (show R.assemble r b ζ ∈ R.fixedSet L a from hb)
    (show R.assemble r d ζ ∈ R.fixedSet L a from hd) hu hv hx
  simp only [smul_eq_mul] at hl ⊢
  linarith [congrArg (· * (c - R.refCost h)) hx]

theorem slide_assemble (s : R.State L) (ε : ℝ) :
    R.assemble s.1 (R.front s + ε) (R.tail s) = R.slide L ε s := by
  have he := R.reassemble (R.slide L ε s)
  rw [R.slide_last,R.tail_slide] at he
  exact he

theorem SlideRoom.interior {R : Retail} {s : R.State L} (hs : R.SlideRoom a L s) :
    R.front s ∈ interior (R.frontRange a s.1 (R.tail s)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ht : Tendsto (fun b => b - R.front s) (𝓝 (R.front s)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (R.front s))).sub
      (tendsto_const_nhds (x := R.front s)))
  filter_upwards [ht.eventually hs] with b hb
  change R.assemble s.1 b (R.tail s) ∈ R.fixedSet L a
  rw [← show R.front s + (b - R.front s) = b by ring,R.slide_assemble]
  exact hb

theorem FixedValue.w_diff {R : Retail} {W : R.State L → ℝ} {s : R.State L}
    (H : R.FixedValue h a c W) (hs : R.SlideRoom a L s) :
    let f := R.fixedW h a W (R.tail s) s.1
    DifferentiableWithinAt ℝ f (Iio (R.front s)) (R.front s) ∧
    DifferentiableWithinAt ℝ f (Ioi (R.front s)) (R.front s) :=
  ⟨(H.w_convex _ _).differentiableWithinAt_Iio_of_mem_interior hs.interior,
    (H.w_convex _ _).differentiableWithinAt_Ioi_of_mem_interior hs.interior⟩

end OWMR.Retail
