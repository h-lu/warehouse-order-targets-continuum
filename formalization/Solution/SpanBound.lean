module

public import Solution.UniformShadow

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β m B d : ℝ} {s : R.State L} {V : R.State L → ℝ}

/-- Shrinking the starting caps to a minimizing split preserves the first Bellman equality. -/
theorem trim_first (H : R.DiscountFacts h β m V) (hs : R.Reduced s)
    {a : R.Action} (ha : R.Allowed s a) (he : V s = R.dp h β V s a) :
    R.Reduced (a.1,s.2) ∧ V (a.1,s.2) = V s := by
  have ht : R.Reduced (a.1,s.2) := ⟨⟨ha.1.1.1,hs.1.2⟩,ha.2⟩
  have hb : R.Allowed (a.1,s.2) a := ⟨⟨ha.1.1,le_rfl⟩,ha.2⟩
  exact ⟨ht,le_antisymm ((H.le ht hb).trans_eq he.symm) (H.mono ht hs rfl ha.1.2)⟩

theorem near_minimal (H : R.DiscountFacts h β m V) (hh : h ∈ R.rates)
    (hβ : β ∈ Ico 0 1) (hd : (min h R.Pmin)⁻¹ ≤ d) :
    let C := R.totalEnd + d * (1 + R.trialGain L)
    ∃ s, R.Reduced s ∧ (∀ i, s.1 i ≤ C) ∧ R.back s ≤ C ∧ V s ≤ m+1 := by
  obtain ⟨_,⟨s,hs,rfl⟩,_,hV⟩ := H.2.2.2.1.exists_between (lt_add_one m)
  obtain ⟨a,ha,he⟩ := H.eq hs
  obtain ⟨ht,ht'⟩ := R.trim_first H hs ha.1 he
  have hc : R.cost h s a ≤ 1 + R.trialGain L := by
    linarith [H.cost_le hβ.1 hs ha.1 he,R.trial_bound hh hβ H]
  have hu := (R.action_bound (q := (s,a)) hh ha.1 hd hc).1
  exact ⟨_,ht,fun i => (R.coord_le_sum ha.1.2 i).trans hu,
    (R.back_le_front ht.1).trans (ht.1.1.trans hu),ht'.le.trans hV.le⟩

theorem trim_caps (hs : R.Reduced s) (hb : ‖s.2‖ ≤ B) :
    ∃ y : R.State L, R.Reduced y ∧ y.2 = s.2 ∧ y.1 ≤ s.1 ∧ ‖y‖ ≤ B := by
  have hB := (norm_nonneg _).trans hb
  have hv := R.topUp_spec hs hs.2
  have he : (∑ i, R.topUp s 0 i) ≤ B := by
    rw [hv.2.2]
    exact max_le (by simpa using hB) ((le_abs_self _).trans ((R.front_norm s).trans hb))
  refine ⟨(R.topUp s 0,s.2),⟨⟨(le_max_right _ _).trans_eq hv.2.2.symm,hs.1.2⟩,hv.1⟩,rfl,hv.2.1,?_⟩
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg hB).mpr fun i =>
    (abs_of_nonneg (hv.1 i)).le.trans ((R.coord_le_sum hv.1 i).trans he)) hb

theorem span_bound (L : ℕ+) (B d : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ h ∈ R.rates, (min h R.Pmin)⁻¹ ≤ d →
      ∀ β ∈ Ico (0:ℝ) 1, ∀ m (V : R.State L → ℝ), R.DiscountFacts h β m V →
        ∀ s, R.Reduced s → ‖s.2‖ ≤ B → V s - m ∈ Icc 0 S := by
  let C := R.totalEnd + d * (1 + R.trialGain L)
  obtain ⟨K,hK,hc⟩ := R.shadow_estimate L B C trivialSeed
  refine ⟨1+K,add_nonneg zero_le_one hK,?_⟩
  intro h hh hd β hβ m V H y hy hb
  obtain ⟨t,ht,hb',hr,ht'⟩ := R.trim_caps hy hb
  obtain ⟨s,hs,hv,hsb,hle⟩ := R.near_minimal H hh hβ hd
  obtain ⟨f,hf,he⟩ := R.infinite_policy L hh hβ
  obtain ⟨π,hu⟩ := R.uses_exists hf s trivialSeed
  obtain ⟨hπ,hval⟩ := R.discount_attain hh hβ he hs hu
  have h := hc h hh β hβ s hv hsb π hπ t ht ht'
  rw [hval,← H.unique hh hβ hs,← H.unique hh hβ ht,
    ← ENNReal.ofReal_add (H.nonneg hs) hK,ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (H.nonneg hs) hK)] at h
  exact ⟨sub_nonneg.mpr (H.lower hy),by linarith [H.mono ht hy hb' hr]⟩

end OWMR.Retail
