module

public import Solution.Nonconstant

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem constant_level {X : Type*} [TopologicalSpace X] {u s : Set X} {x y : X}
    {f : X → ℝ} {a : ℝ} (hc : IsPreconnected s) (hs : s ⊆ u) (hf : ContinuousOn f u)
    (hl : ∀ z ∈ s, f z = a → ∀ᶠ z' in 𝓝[u] z, f z' = f z)
    (hx : x ∈ s) (ha : f x = a) (hy : y ∈ s) : f y = a := by
  let := isPreconnected_iff_preconnectedSpace.mp hc
  let T := {z : s | f z = a}
  have ht : IsClopen T := by
    refine ⟨isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hf.mono hs))
      continuous_const,isOpen_iff_mem_nhds.mpr ?_⟩
    intro z hz
    have hv : Tendsto (fun z : s => z.val) (𝓝 z) (𝓝[u] z.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,Eventually.of_forall
        fun z => hs z.property⟩
    filter_upwards [hv.eventually (hl z.val z.property hz)] with z' hz'
    exact hz'.trans hz
  exact show (⟨y,hy⟩ : s) ∈ T by rw [ht.eq_univ ⟨⟨x,hx⟩,ha⟩]; trivial

theorem min_cap (R : Retail) {f : R.Vec → ℝ} {p : ℝ}
    (hf : ContinuousOn f R.box) (hB : ∀ D ∈ R.box, f D ≤ p + ∑ i, D i)
    (hl : ∀ D ∈ R.box, f D < p + ∑ i, D i → ∀ᶠ E in 𝓝[R.box] D, f E = f D)
    (D : R.Vec) (hd : D ∈ R.box) : f D = min (f R.A) (p + ∑ i, D i) := by
  have hs : Icc D R.A ⊆ R.box := fun _ hx => ⟨hd.1.trans hx.1,hx.2⟩
  have hx : D ∈ Icc D R.A := ⟨le_rfl,hd.2⟩
  have hy : R.A ∈ Icc D R.A := ⟨hd.2,le_rfl⟩
  have he (a : ℝ) (ha : a < p + ∑ i, D i) (z : R.Vec) (hz : z ∈ Icc D R.A) (hh : f z = a) :
      ∀ᶠ t in 𝓝[R.box] z, f t = f z := hl z (hs hz) (hh.trans_lt (ha.trans_le
    (add_le_add_right (Finset.sum_le_sum fun i _ => hz.1 i) _)))
  rcases (hB D hd).eq_or_lt with hu|hu
  · by_cases hv : f R.A < p + ∑ i, D i
    · exact (constant_level (convex_Icc _ _).isPreconnected hs hf (he _ hv) hy rfl hx).trans
        (min_eq_left hv.le).symm
    · exact hu.trans (min_eq_right (not_lt.mp hv)).symm
  · rw [constant_level (convex_Icc _ _).isPreconnected hs hf (he _ hu) hx rfl hy,
      min_eq_left hu.le]

end OWMR.Retail
