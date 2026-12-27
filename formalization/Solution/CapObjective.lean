module

public import Solution.Continuation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a β e r b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {v w : R.Vec}

/-- Shape and coordinate identities for an objective with a continuation. -/
structure Detailed (a e : ℝ) (V : R.State L → ℝ) : Prop extends R.CapShape a V, R.ByCaps a e V

theorem sum_update (f : Fin R.n → ℝ → ℝ) (v : R.Vec) (i : Fin R.n) (x : ℝ) :
    (∑ j, f j (Function.update v i x j)) - (∑ j, f j (v j)) = f i x - f i (v i) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    rw [Function.update_of_ne hj,sub_self]

theorem total_update (v : R.Vec) (i : Fin R.n) (x : ℝ) :
    (∑ j, Function.update v i x j) = (∑ j, v j) + (x - v i) := by
  have he := R.sum_update (fun _ t => t) v i x
  linarith

theorem update_nonneg (hv : 0 ≤ v) (i : Fin R.n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Function.update v i x := by
  intro j
  rcases eq_or_ne j i with rfl|hj
  · simpa
  · rw [Function.update_of_ne hj]; exact hv j

namespace Detailed
variable {R : Retail} {V : R.State L → ℝ} {v : R.Vec} (S : R.Detailed a e V)
include S

theorem scale (hb : 0 ≤ β) : R.Detailed a e (β • V) :=
  ⟨S.toCapShape.scale hb,S.toByCaps.scale β⟩

theorem sum (h : ℝ) (hζ : ζ ∈ R.generated L a) (hv : 0 ≤ v) :
    R.fixedJ h a V ζ v =
      R.continuation a V ζ (R.allAt e) + ∑ i, R.piece h a e V ζ i (v i) := by
  have he := (S.form _ hζ).sum _ hv
  change _ = ∑ i, R.correction a e V ζ i (v i) at he
  simp only [fixedJ,piece,Finset.sum_add_distrib]
  linarith

theorem flat (hζ : ζ ∈ R.generated L a) (i : Fin R.n) {x : ℝ} (hx : e ≤ x) :
    R.correction a e V ζ i x = 0 := sub_eq_zero.mpr ((S.form _ hζ).flat i x hx)

theorem vanish (hz : R.Dormant a e ζ) (i : Fin R.n) {x : ℝ} (hx : 0 ≤ x) :
    R.correction a e V ζ i x = 0 := sub_eq_zero.mpr (S.dormant _ hz i x hx)

theorem increasing (hh : h ∈ R.rates) (hζ : ζ ∈ R.generated L a) (he : 0 ≤ e)
    (i : Fin R.n) : StrictMonoOn (R.piece h a e V ζ i) (Ici e) := by
  intro x hx y hy hxy
  rw [piece,piece,S.flat hζ _ hx,S.flat hζ _ hy,add_zero,add_zero]
  exact R.phi_strict i hh (he.trans hx) (he.trans hy) hxy

theorem update (h : ℝ) (hζ : ζ ∈ R.generated L a) (hv : 0 ≤ v) (i : Fin R.n)
    {x : ℝ} (hx : 0 ≤ x) :
    R.fixedJ h a V ζ (Function.update v i x) - R.fixedJ h a V ζ v =
      R.piece h a e V ζ i x - R.piece h a e V ζ i (v i) := by
  rw [S.sum _ hζ (R.update_nonneg hv _ hx),S.sum _ hζ hv,add_sub_add_left_eq_sub,R.sum_update]

theorem component_bound (hh : h ∈ R.rates) (hζ : ζ ∈ R.generated L a) (he : 0 ≤ e)
    (hv : 0 ≤ v)
    (hm : ∀ w : R.Vec, 0 ≤ w → w ≤ v → b ≤ (∑ i, w i) →
      R.fixedJ h a V ζ v ≤ R.fixedJ h a V ζ w) (i : Fin R.n) :
    v i ≤ max b e := by
  by_contra! hgt
  have hn := he.trans (le_max_right b e)
  let x := Function.update v i (max b e)
  have hl : x ≤ v := by
    intro j
    rcases eq_or_ne j i with rfl|hj
    · simpa [x] using hgt.le
    · simp [x,hj]
  have hx := R.update_nonneg hv i hn
  have hu : b ≤ ∑ j, x j := (le_max_left _ e).trans ((Function.update_self i (max b e) v).ge.trans
    (Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i)))
  have hlt := S.increasing hh hζ he i (le_max_right b e)
    ((le_max_right b e).trans hgt.le) hgt
  exact (not_lt.mpr (hm x hx hl hu)) (sub_neg.mp ((S.update h hζ hv i hn).trans_lt
    (sub_neg.mpr hlt)))

end Detailed
end OWMR.Retail
