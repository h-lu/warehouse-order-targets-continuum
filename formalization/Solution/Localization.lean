module

public import Solution.ReceiptRate

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {P : ℝ → Prop} {h a : ℝ}

theorem Interior.right (H : R.Interior L)
    (hp : ∀ᶠ h in 𝓝[>] (R.threshold L), P h) : R.RightOf L P := by
  obtain ⟨x,hx,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨y,hy,hl⟩ := exists_between (lt_min (show R.threshold L < x from hx) H.1)
  refine ⟨y-R.threshold L,sub_pos.mpr hy,?_,?_⟩
  · rw [add_sub_cancel]; exact (lt_min_iff.mp hl).2
  · rw [add_sub_cancel]
    exact fun _ h' => he ⟨h'.1,h'.2.trans (lt_min_iff.mp hl).1⟩

theorem RightOf.eventually (H : R.RightOf L P) : ∀ᶠ h in 𝓝[>] (R.threshold L), P h := by
  obtain ⟨η,hη,_,hp⟩ := H
  exact mem_of_superset (Ioo_mem_nhdsGT (lt_add_of_pos_right _ hη)) fun _ => hp _

theorem Interior.edge_neg (H : R.Interior L) (hh : h ∈ R.rates) (hr : R.threshold L < h) :
    deriv (R.receipt L h) (R.edge L) < 0 := by
  rw [R.deriv_edge hh,neg_neg_iff_pos,← H.root]
  exact R.B_strict L.pos ⟨H.rate.1.le,H.rate.2⟩ ⟨hh.1.le,hh.2⟩ hr

theorem Interior.locate (H : R.Interior L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (R.threshold L), ∀ a, R.receipt L h a ≤ R.receipt L h (R.edge L) →
      a ∈ Ioo (-R.LA L) 0 ∧ a - R.edge L ∈ Ico 0 ε := by
  have h₀ : R.edge L < 0 := sub_neg.mpr (R.d_lt_total.trans_le (R.total_le_LA L))
  let δ := min ε (-R.edge L)
  have hx : R.edge L < R.edge L + δ := lt_add_of_pos_right _ (lt_min he (neg_pos.mpr h₀))
  have ha := H.best (R.edge L + δ)
  have hlt := ha.1.lt_of_ne (fun hu => hx.ne (ha.2 hu.symm).symm)
  have ht := fun b => (R.receipt_rate L b (show R.threshold L ∈ Ioo 0 R.Hmin from
    ⟨H.rate.1,H.1⟩)).tendsto
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds H.near,
    eventually_nhdsWithin_of_eventually_nhds ((ht _).eventually_lt (ht _) hlt)]
    with h hr hh hu a hb
  have hc : h ∈ R.rates := ⟨hh.1,hh.2.le⟩
  have hv := R.convex_receipt hc L
  have hl : R.edge L ≤ a := by
    by_contra! hl
    have hy := hv.slope_le_deriv (mem_univ _) (mem_univ _) hl (R.diff_receipt hc _ _)
    rw [slope_def_field] at hy
    exact (H.edge_neg hc hr).not_ge
      ((div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hl.le)).trans hy)
  have hz : a < R.edge L + δ := by
    by_contra! hz
    have hm := (hv.strictMonoOn (mem_univ _) hx hu).monotoneOn
    exact hu.not_ge ((hm ⟨mem_univ _,le_rfl⟩ ⟨mem_univ _,hz⟩ hz).trans hb)
  have h₁ : -R.LA L < R.edge L := by unfold edge LA; linarith [R.d_pos]
  exact ⟨⟨h₁.trans_le hl,by linarith [show δ ≤ -R.edge L from min_le_right _ _]⟩,
    sub_nonneg.mpr hl,by linarith [show δ ≤ ε from min_le_left _ _]⟩

theorem localization_proof (R : Retail) : R.localizationGoal := by
  intro L H ε he
  apply H.right
  filter_upwards [H.locate he,eventually_nhdsWithin_of_eventually_nhds H.near] with h ht hh μ a hu hp
  have hr : h ∈ R.rates := ⟨hh.1,hh.2.le⟩
  obtain ⟨b,hb,_⟩ := R.root_receipt hr L.pos
  obtain ⟨g,hg,hc,hl⟩ := R.min_gain hr hu
  have hle := (ENNReal.ofReal_le_ofReal_iff hg.1).mp
    ((R.constant_receipt hr hu.1.1 hp).trans_eq hc)
  obtain ⟨ha,hd⟩ := ht a (hle.trans hl)
  refine ⟨ha,hd,b,g,hb,hg,(hb a).1,hle,hl,fun c V G => ?_⟩
  have he := (R.fixedValue_proof L h hr a ha).2.2 c V G
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff hg.1).mp
    ((he.2.2 _ hu.1.1 hp).2.trans_eq hc)) (he.1 _ hg)

end OWMR.Retail
