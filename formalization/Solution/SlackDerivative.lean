module

public import Solution.FlatPiece

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c y : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {i : Fin R.n} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

theorem SmallOffset.zero_slope (H : R.SmallOffset L h r e)
    (G : R.FixedValue h (R.edge L + e) c V) (hz : ζ ∈ R.generated L (R.edge L + e))
    (i : Fin R.n) (hy : 0 < y)
    (hf : ∀ᵐ D ∂R.day, ∀ᶠ x in 𝓝 y, 0 ≤ x →
      V (R.fixedNext (R.edge L + e) ζ (R.atOne e i x) D) =
        V (R.fixedNext (R.edge L + e) ζ (R.atOne e i y) D)) :
    HasDerivWithinAt (R.correction (R.edge L + e) e V ζ i) 0 (Iio y) y := by
  let f := fun x D => V (R.fixedNext (R.edge L + e) ζ (R.atOne e i x) D)
  let q := fun x D => (f x D - f y D)/(x-y)
  have hi (x) (hx : 0 ≤ x) : Integrable (f x) R.day :=
    H.expectation_int G.cont hz (R.one_nonneg H.nonneg _ hx)
  have he : ∀ᶠ x in 𝓝[<] y, 0 < x := eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hy)
  obtain ⟨K,hK,hk⟩ := G.2.2.2.1
  have hb (x) (hx : 0 < x) (hxy : x < y) : ∀ᵐ D ∂R.day, ‖q x D‖ ≤ K := by
    filter_upwards [R.day_ae] with D hd
    dsimp only [q]
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy.ne))]
    exact ((hk _ (H.successor hz (R.one_nonneg H.nonneg i hx.le) hd)).2 _
      (H.successor hz (R.one_nonneg H.nonneg i hy.le) hd)).trans
      (mul_le_mul_of_nonneg_left (R.one_distance _ _ _ _ _ _ _) hK)
  have ht := tendsto_integral_filter_of_dominated_convergence (F := q) (l := 𝓝[<] y)
    (f := fun _ => (0:ℝ)) (μ := R.day) (fun _ => K)
    (he.mono fun x hx => (((hi x hx.le).sub (hi y hy.le)).div_const _).aestronglyMeasurable)
    ((he.and self_mem_nhdsWithin).mono fun x hx => hb x hx.1 hx.2) (integrable_const _)
    (hf.mono fun D hd => tendsto_const_nhds.congr' ((he.and
      (eventually_nhdsWithin_of_eventually_nhds hd)).mono fun x hx => by
        simp only [q,f,hx.2 hx.1.le,sub_self,zero_div]))
  rw [integral_zero] at ht
  refine (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mpr (ht.congr' ?_)
  filter_upwards [he] with x hx
  simp only [q,slope_def_field,integral_div,integral_sub (hi x hx.le) (hi y hy.le),correction,
    sub_sub_sub_cancel_right]
  rfl

theorem CapProblem.strict_if_pos (H : R.CapProblem h r e c V t l) (i : Fin R.n)
    (hp : 0 < t (R.highTail L (R.edge L + e)) i) :
    t (R.highTail L (R.edge L + e)) i < R.benchmark L h (R.edge L + e) e l i := by
  by_contra! hbad
  let Z := R.highTail L (R.edge L + e)
  have hz := R.high_generated L (R.edge L + e)
  have hq := H.offset.zero_slope H.value hz i hp (R.inside_day.mono fun _ hd =>
    H.locally_constant hd i hbad)
  have hd := ((R.hasDerivAt_phi i h (t Z i)).hasDerivWithinAt (s := Iio (t Z i))).add hq
  have hl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hd
  have h₁ := R.deriv_lt_price i (R.price_of_rate H.offset.rate)
    ((neg_lt_zero.mpr (R.positive i).2.2).trans H.offset.rate.1) (sub_lt_self _ hp)
  apply (not_le.mpr (add_pos_of_pos_of_nonneg (sub_pos.mpr h₁) le_rfl))
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds hp)] with x hx hn
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((H.min hz i).2 _ hn.le).1)
    (sub_nonpos.mpr (le_of_lt hx))

end OWMR.Retail
