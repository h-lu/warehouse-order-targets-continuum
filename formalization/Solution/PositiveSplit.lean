module

public import Solution.SlackDerivative

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {w : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

theorem phi_small (R : Retail) (hh : h ∈ R.rates) (i : Fin R.n) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), R.phi h i δ < m * δ := by
  have hd := R.hasDerivAt_phi i h 0
  rw [sub_zero,R.deriv_at_u i (R.price_of_rate hh),sub_self] at hd
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hm)] with δ hδ h
  rw [slope_def_field,R.phi_zero,sub_zero,sub_zero] at h
  exact (div_lt_iff₀ hδ).mp h

theorem secant_saving {f : ℝ → ℝ} {x y δ : ℝ} (hf : ConvexOn ℝ (Ici 0) f) (hx : 0 ≤ x)
    (hd : 0 < δ) (hl : δ < y-x) :
    f (y-δ) ≤ f y - (f x - f y)/(x-y) * δ := by
  have hxy : x < y := sub_pos.mp (hd.trans hl)
  have hp : x < y-δ := by linarith
  have hl' := hf.secant_mono (hx.trans hxy.le) hx (hx.trans hp.le) hxy.ne
    (sub_lt_self y hd).ne hp.le
  have hneg : y-δ-y < 0 := by linarith
  linarith [(le_div_iff_of_neg hneg).mp hl']

theorem CapProblem.positive (H : R.CapProblem h r e c V t l)
    (hz : ζ ∈ R.generated L (R.edge L + e)) (P : R.OpenSplit h (R.edge L + e) V ζ b w)
    (hb : (∑ k, t ζ k) < b) (i : Fin R.n) : 0 < w i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_lt_of_sum_lt (hb.trans_le P.total)
  have hn := (H.min hz j).1.1
  have hp := hn.trans_lt hj
  by_contra! hi
  have he := hi.antisymm (P.nonneg i)
  have hne : j ≠ i := by rintro rfl; exact hp.not_ge hi
  let f := R.piece h (R.edge L + e) e V ζ j
  let m := (f (t ζ j) - f (w j)) / (t ζ j - w j)
  have hm : 0 < m := by
    apply div_pos_of_neg_of_neg _ (sub_neg.mpr hj)
    have hh := (H.min hz j).2 _ hp.le
    exact sub_neg.mpr (hh.1.lt_of_ne fun h => hj.ne (hh.2 h.symm).symm)
  obtain ⟨δ,hδ,hl,hφ⟩ := (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < w j - t ζ j ∧
      R.phi h i δ < m * δ from Eventually.and self_mem_nhdsWithin
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.mpr hj))).and
        (phi_small R H.offset.rate i hm))).exists
  have hsave : f (w j-δ) ≤ f (w j) - m*δ :=
    secant_saving (H.offset.piece_convex H.details hz j) hn hδ hl
  have ht := P.exchange H.details hz hne hδ.le (hl.le.trans (sub_le_self _ hn))
  rw [he,zero_add] at ht
  have hu := H.offset.correction_anti H.details.toCapShape hz i
    (show (0:ℝ) ∈ Ici 0 from le_rfl) hδ.le hδ.le
  change f (w j) + _ ≤ f (w j-δ) + _ at ht
  have hlt : R.piece h (R.edge L + e) e V ζ i δ < R.piece h (R.edge L + e) e V ζ i 0 + m*δ := by
    rw [piece,piece,R.phi_zero]
    linarith
  linarith

end OWMR.Retail
