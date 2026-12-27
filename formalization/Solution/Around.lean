module

public import Solution.CompactStates

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h b : ℝ} {P : ℝ → Prop}

theorem Interior.rate (_H : R.Interior L) : R.threshold L ∈ R.rates := (R.cutoff L.pos).1

theorem Interior.root (H : R.Interior L) : R.B L (R.threshold L) = 0 :=
  (R.cutoff L.pos).2.2.2 H.1

theorem Interior.best (H : R.Interior L) :
    R.BestReceipt L (R.threshold L) (R.edge L) := by
  obtain ⟨a,ha,_,_,_,_,he⟩ := (R.receipt_analysis L L.pos _ H.rate).2.2.2.2
  exact (he.mpr H.root) ▸ ha

theorem Interior.room (H : R.Interior L) : R.U (-R.Pmin) < R.U (R.threshold L) - R.d :=
  lt_of_not_ge fun he => H.2.ne (R.deriv_G_low he).symm

theorem Interior.around (H : R.Interior L) (h : ∀ᶠ y in 𝓝 (R.threshold L), P y) :
    R.Around L P := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min hr
    (lt_min H.rate.1 (sub_pos.mpr H.1)))
  obtain ⟨he₁,he'⟩ := lt_min_iff.mp he
  exact ⟨ε,hε,sub_pos.mpr (lt_min_iff.mp he').1,by linarith [(lt_min_iff.mp he').2],
    fun h hh => hb (by rw [Real.dist_eq]; exact hh.trans he₁)⟩

theorem Around.eventually (H : R.Around L P) : ∀ᶠ h in 𝓝 (R.threshold L), P h := by
  obtain ⟨ε,hε,_,_,h⟩ := H
  exact Metric.eventually_nhds_iff.mpr ⟨ε,hε,fun _ ht => h _ (by rwa [← Real.dist_eq])⟩

theorem Interior.near (H : R.Interior L) :
    ∀ᶠ h in 𝓝 (R.threshold L), h ∈ Ioo 0 R.Hmin :=
  Ioo_mem_nhds H.rate.1 H.1

variable (R)

theorem prices_nhds (hh : h ∈ Ioo 0 R.Hmin) : R.prices ∈ 𝓝 h :=
  Icc_mem_nhds ((neg_lt_zero.mpr R.Pmin_pos).trans hh.1) hh.2

theorem U_at (hh : h ∈ Ioo 0 R.Hmin) : ContinuousAt R.U h :=
  R.cont_U.continuousAt (R.prices_nhds hh)

theorem u_at (i : Fin R.n) (hh : h ∈ Ioo 0 R.Hmin) : ContinuousAt (R.u i) h :=
  (R.cont_u i).continuousAt (mem_of_superset (R.prices_nhds hh) (fun _ => R.price_mem i))

theorem static_at (hh : h ∈ Ioo 0 R.Hmin) (b : ℝ) :
    ContinuousAt (fun x : ℝ × ℝ => R.staticSplit x.1 x.2) (h,b) := by
  apply continuousAt_pi.mpr
  intro i
  have hc : Continuous (fun y => R.u i (deriv R.G y)) :=
    (R.cont_u i).comp_continuous R.cont_deriv_G (fun y => R.price_mem i (R.deriv_G_mem y))
  exact ((R.u_at i hh).comp (x := (h,b)) continuousAt_fst).sub
    (hc.continuousAt.comp (((R.U_at hh).comp (x := (h,b)) continuousAt_fst).sub
      (continuousAt_snd.max continuousAt_const)))

theorem static_zero (hh : h ∈ R.rates) (hb : b ≤ 0) : R.staticSplit h b = 0 := by
  ext i
  simp [staticSplit,max_eq_right hb,R.deriv_G_U (R.price_of_rate hh)]

theorem static_eq (hb : R.U (-R.Pmin) ≤ R.U h - max b 0) :
    R.greedy h b = R.staticSplit h b := by
  ext i
  simp only [greedy,staticSplit,R.assignment_eq hb]

end OWMR.Retail
