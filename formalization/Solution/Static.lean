module

public import Solution.Around

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {h b x y T : ℝ}

theorem static_mono (h : ℝ) (i : Fin R.n) : Monotone (fun b => R.staticSplit h b i) := by
  intro x y hxy
  have h' : R.U h - max y 0 ≤ R.U h - max x 0 :=
    sub_le_sub_left (max_le_max hxy le_rfl) _
  have h₁ := R.deriv_G_mono h'
  have h₂ := (R.u_strict i).monotoneOn (R.price_mem i (R.deriv_G_mem (R.U h - max y 0)))
    (R.price_mem i (R.deriv_G_mem (R.U h - max x 0))) h₁
  exact sub_le_sub_left h₂ _

theorem static_inside (hh : h ∈ R.rates) (hb : 0 < b)
    (hy : R.U (-R.Pmin) < R.U h - max b 0) (i : Fin R.n) :
    R.staticSplit h b i ∈ Ioo 0 (R.u i h) := by
  have hp := R.price_of_rate hh
  have hm := R.price_mem i (R.deriv_G_mem (R.U h - max b 0))
  have hu := R.U_strict.monotoneOn hp R.price_high hh.2
  have hx := R.deriv_G_strict (left_mem_Icc.mpr
    (R.U_strict.monotoneOn R.price_low R.price_high R.price_lt.le))
    ⟨hy.le,(sub_le_self _ (le_max_right _ _)).trans hu⟩ hy
  rw [R.deriv_G_U R.price_low] at hx
  have h₁ := R.u_strict i (left_mem_Icc.mpr
    (show -R.P i ≤ R.H i by linarith [(R.positive i).2.1,(R.positive i).2.2])) hm
      ((neg_le_neg (R.Pmin_le i)).trans_lt hx)
  rw [R.u_left] at h₁
  exact ⟨sub_pos.mpr (R.u_strict i hm (R.price_mem i hp)
    (R.deriv_G_lt hp ((neg_lt_zero.mpr R.Pmin_pos).trans hh.1)
      (sub_lt_self _ (hb.trans_le (le_max_left _ _))))),sub_lt_self _ h₁⟩

theorem static_diff (hh : h ∈ R.rates)
    (hu : ∀ b ≤ T, R.U (-R.Pmin) < R.U h - max b 0)
    (i : Fin R.n) (hx : x ≤ T) (hy : y ≤ T) (hxy : x ≤ y) :
    R.staticSplit h y i - R.staticSplit h x i ≤ y-x := by
  have hs (b) (hb : b ≤ T) : (∑ j, R.staticSplit h b j) = max b 0 := by
    rw [← R.static_eq (hu b hb).le,R.greedy_sum hh]
  have ht := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => R.staticSplit h y j - R.staticSplit h x j)
    (fun j _ => sub_nonneg.mpr (R.static_mono h j hxy)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib,hs _ hy,hs _ hx] at ht
  exact ht.trans (by grind)

theorem static_proof : R.staticGoal := by
  intro L H
  have h := H.room
  obtain ⟨δ,hδ,hu⟩ := exists_between (sub_pos.mpr h)
  have ht := (R.U_at ⟨H.rate.1,H.1⟩).tendsto
  refine ⟨δ,hδ,H.around ?_⟩
  filter_upwards [H.near,ht.eventually (lt_mem_nhds
    (show R.U (-R.Pmin) + (R.d + δ) < R.U (R.threshold L) by linarith))] with h h' hu'
  have hh : h ∈ R.rates := ⟨h'.1,h'.2.le⟩
  have hy (b : ℝ) (hb : b ≤ R.d + δ) : R.U (-R.Pmin) < R.U h - max b 0 :=
    lt_sub_iff_add_lt.mpr ((add_le_add_right
      (max_le hb (add_pos R.d_pos hδ).le) _).trans_lt hu')
  constructor
  · intro b hb
    have he := R.static_eq (hy b hb).le
    exact ⟨he ▸ R.greedy_split hh b,fun _ hv => (R.split_unique hh (hy b hb).le hv).trans he,
      R.static_zero hh,fun ht => R.static_inside hh ht (hy b hb),R.static_at h' b⟩
  · intro i
    refine ⟨(R.static_mono h i).monotoneOn _,fun x hx y hy' => ?_⟩
    rcases le_total x y with hxy|hxy
    · rw [abs_of_nonpos (sub_nonpos.mpr (R.static_mono h i hxy)),neg_sub,
        abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
      exact R.static_diff hh hy i hx hy' hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (R.static_mono h i hxy)),
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact R.static_diff hh hy i hy' hx hxy

end OWMR.Retail
