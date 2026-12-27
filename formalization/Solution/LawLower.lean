module

public import Solution.MinLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h c : ℝ} {V : R.State L → ℝ}
  {z : Seed} {ξ : R.Stock L} {π : R.Policy L z}

theorem lower_upper (N : ℕ → ℝ≥0∞) : lowerAverage N ≤ upperAverage N :=
  liminf_le_limsup

theorem physical_law (hh : h ∈ R.rates) (hξ : R.Valid ξ) (hπ : R.Admissible univ ξ π)
    (hf : lowerAverage (R.N h ξ π) ≠ ⊤) :
    ∃ μ : Measure (R.Pair L), R.FiniteLaw μ ∧ R.lawCost h μ ≤ lowerAverage (R.N h ξ π) := by
  obtain ⟨_,_,_,_,hc⟩ := R.clipping_proof L h hh ξ hξ
  obtain ⟨ρ,hρ,_,_⟩ := hc _ z π hπ
  obtain ⟨j,hj,ht⟩ := liminf_subsequence (fun t => R.N h ξ π t / (t:ℝ≥0∞))
  let b := lowerAverage (R.N h ξ π)
  have he : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hf
  have ht' : Tendsto (fun k => R.N h ξ π (j k) / (j k:ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal b.toReal)) := by rw [he]; exact ht
  obtain ⟨_,_,_,μ,_,_,hu,hle⟩ := R.physicalOccupation_proof L h hh ξ hξ
    (fun _ => z) (fun _ => π) (fun _ => ρ) j b.toReal ENNReal.toReal_nonneg
      (fun k => ⟨hπ,hρ⟩) hj.tendsto_atTop ht'
  exact ⟨μ,hu,hle.trans_eq he⟩

theorem physical_lower (H : R.Constructed h c V) (hh : h ∈ R.rates) (hc : 0 ≤ c)
    (hξ : R.Valid ξ) (hπ : R.Admissible univ ξ π) :
    ENNReal.ofReal c ≤ lowerAverage (R.N h ξ π) := by
  by_cases hf : lowerAverage (R.N h ξ π) = ⊤
  · rw [hf]; exact le_top
  obtain ⟨_,hu,hle⟩ := R.physical_law hh hξ hπ hf
  exact (H.law hh hc hu).1.trans hle

theorem process_lower (H : R.Constructed h c V) (hh : h ∈ R.rates) (hc : 0 ≤ c)
    (Q : ℕ → Measure (R.Process L)) (N : ℕ → ℕ) (hq : ∀ k, R.Lawful (Q k))
    (hn : Tendsto N atTop atTop) :
    ENNReal.ofReal c ≤ liminf (fun k => R.processCost h (Q k) (N k) / (N k : ℝ≥0∞)) atTop := by
  let f := fun k => R.processCost h (Q k) (N k) / (N k : ℝ≥0∞)
  let b := liminf f atTop
  by_cases hb : b = ⊤
  · exact le_top.trans_eq hb.symm
  obtain ⟨j,hj,ht⟩ := liminf_subsequence f
  have he : b < ENNReal.ofReal (b.toReal+1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)).mpr (lt_add_one _)
  have hu := (ht.eventually (gt_mem_nhds he)).mono fun _ h' => h'.le
  obtain ⟨_,_,_,μ,_,_,hm,hle⟩ := R.occupation_proof L h hh (Q ∘ j) (N ∘ j)
    (hn.comp hj.tendsto_atTop) (fun k => R.lawful_capped (hq _)) ⟨_,hu⟩
    (by simpa only [Function.comp_apply,R.no_bad (hq _)] using
      (tendsto_const_nhds (x := (0:ℝ≥0∞)) (f := atTop (α := ℕ))))
  exact (H.law hh hc hm).1.trans (hle.trans_eq ht.liminf_eq)

end OWMR.Retail
