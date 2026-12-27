module

public import Solution.FixedBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a c : ℝ} {V : R.State L → ℝ}

def centered (L : ℕ+) (h a β : ℝ) (s : R.State L) :=
  R.fixedPV h a β s - R.fixedInf L h a β

theorem fixed_limit (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0) :
    ∃ c V, R.FixedLimit (L := L) h a c V ∧ ContinuousOn V (R.fixedSet L a) ∧ 0 ≤ c := by
  obtain ⟨b,hb,hb',ht⟩ := discounts_exist
  have H (n) : R.FixedParams L h a (b n) :=
    ⟨hh,ha,le_trans (by norm_num) (hb' n).1,(hb' n).2⟩
  obtain ⟨c,hc,j,hj,ht'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (1-b n)*R.fixedInf L h a (b n)) (fun n => (H n).norm_gain)
  obtain ⟨K,hK,hu⟩ := R.fixed_uniform L
  have hk (n) := hu _ _ _ (H (j n))
  obtain ⟨V,hV,k,hk',he⟩ := converge_subseq (R.fixed_closed L a)
    (f := fun n => R.centered L h a (b (j n))) (K := fun _ => K)
    (fun _ _ => ⟨hK,fun n s t hs ht _ _ => (hk n s hs).2 t ht⟩)
    (fun s hs => ⟨K,fun n =>
      (abs_of_nonneg (hk n s hs).1.1).le.trans (hk n s hs).1.2⟩)
  let β := b ∘ j ∘ k
  have h' := hj.comp hk'
  exact ⟨c,V,⟨β,R.fixedInf L h a ∘ β,R.fixedPV h a ∘ β,hb.comp h',fun _ => hb' _,
    ht.comp h'.tendsto_atTop,fun n _ hs => ⟨(H _).nonneg hs,(H _).identifies hs⟩,
    fun _ => (H _).glb,ht'.comp hk'.tendsto_atTop,he⟩,hV,hc.1⟩

structure FlatLimit (h a c : ℝ) (V : R.State L → ℝ) (β : ℕ → ℝ) : Prop where
  params : ∀ n, R.FixedParams L h a (β n)
  limit : Tendsto β atTop (𝓝 1)
  gain : Tendsto (fun n => (1-β n)*R.fixedInf L h a (β n)) atTop (𝓝 c)
  uniform : OnBounds (R.fixedSet L a) (fun n => R.centered L h a (β n)) V

theorem FixedLimit.recover {R : Retail} {V : R.State L → ℝ}
    (H : R.FixedLimit h a c V) (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0) :
    ∃ β, R.FlatLimit h a c V β := by
  obtain ⟨β,m,v,_,hb,ht,hv,hm,hg,hu⟩ := H
  have P (n) : R.FixedParams L h a (β n) :=
    ⟨hh,ha,le_trans (by norm_num) (hb n).1,(hb n).2⟩
  have he (n) : EqOn (R.fixedPV h a (β n)) (v n) (R.fixedSet L a) := by
    intro s hs
    exact (ENNReal.ofReal_eq_ofReal_iff ((P n).nonneg hs) (hv n _ hs).1).mp
      (((P n).identifies hs).symm.trans (hv n s hs).2)
  have hi (n) : R.fixedInf L h a (β n) = m n := by
    apply (P n).glb.unique
    rw [(he n).image_eq]
    exact hm n
  refine ⟨β,P,ht,hg.congr' (Eventually.of_forall fun n => by simp only [hi]),fun B ε hε => ?_⟩
  filter_upwards [hu B ε hε] with n hn s hs hb'
  unfold centered
  rw [hi,he n hs]
  exact hn _ hs hb'

end OWMR.Retail
