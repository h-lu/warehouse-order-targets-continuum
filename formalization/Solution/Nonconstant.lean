module

public import Solution.HistoryTest

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c d : ℝ}

theorem Gain.unique (H : R.Gain L h c) (G : R.Gain L h d) : c = d :=
  (ENNReal.ofReal_eq_ofReal_iff H.1 G.1).mp
    ((H.2 _ (R.zero_valid L)).symm.trans (G.2 _ (R.zero_valid L)))

theorem Gain.constructed (H : R.Gain L h c) (hh : h ∈ R.rates) :
    ∃ V : R.State L → ℝ, R.Constructed h c V := by
  obtain ⟨g,V,_,_,_,_,hg⟩ := R.value_proof.2 L {h} (.inl ⟨h,hh,rfl⟩)
  obtain ⟨E,G⟩ := hg h rfl
  rw [H.unique G.1]
  exact ⟨V h,E.1⟩

theorem small_interior (R : Retail) {x : ℝ} (hx : 0 < x) :
    ∃ u ∈ interior R.box, (∑ i, u i) ∈ Ioo 0 x := by
  obtain ⟨z,hz,h⟩ := exists_between (lt_min zero_lt_one (div_pos hx R.total_pos))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  let u := fun i => z * R.A i
  have hu : u ∈ R.openBox 0 R.A := fun i => ⟨mul_pos hz (R.positive i).1,
    mul_lt_of_lt_one_left (R.positive i).1 h₁⟩
  have hs : R.openBox 0 R.A ⊆ R.box :=
    fun _ hy => ⟨fun i => (hy i).1.le,fun i => (hy i).2.le⟩
  refine ⟨u,mem_interior_iff_mem_nhds.mpr (mem_of_superset ((R.open_rectangle _ _).mem_nhds hu) hs),?_⟩
  rw [show (∑ i, u i) = z * R.total from (Finset.mul_sum _ _ _).symm]
  exact ⟨mul_pos hz R.total_pos,(lt_div_iff₀ R.total_pos).mp h₂⟩

theorem SmallOffset.inconsistent (H : R.SmallOffset L h r e) (I : R.Interior L)
    (hh : R.threshold L < h) (hc : R.Gain L h c) {W : R.State L → ℝ}
    (G : R.FixedValue h (R.edge L + e) c W) : False := by
  obtain ⟨V,C⟩ := hc.constructed H.rate
  obtain ⟨s,_,hs⟩ := R.historyTest_proof L h r e H c V W C hc G
  obtain ⟨f,F⟩ := G.2.2.2.2.1
  obtain ⟨hn,_,hz,hp⟩ := hs f F
  rcases H.nonneg.eq_or_lt with he|he
  · exact (I.edge_neg H.rate hh).ne (hz he.symm)
  obtain ⟨u,hu,hx⟩ := R.small_interior (show 0 < R.total - R.d - e by linarith [H.total])
  exact (hp he u hu hx).not_ge ((hn u (interior_subset hu) hx.1).left_bound F)

theorem nonconstant_proof (R : Retail) : R.nonconstantGoal := by
  intro L I
  obtain ⟨r,ε,he,_,ho⟩ := R.offset_proof L I
  apply I.right
  filter_upwards [self_mem_nhdsWithin,(R.localization_proof L I ε he).eventually,
    eventually_nhdsWithin_of_eventually_nhds ho.eventually] with h hh hl hn μ hμ a ha
  obtain ⟨hc,hx,_,g,_,hg,_,_,_,hv⟩ := hl μ a hμ ha
  have H := hn (a - R.edge L) hx
  obtain ⟨c,W,G⟩ := (R.fixedValue_proof L h H.rate a hc).2.1
  have heq := hv c W G
  subst c
  exact H.inconsistent I hh hg (by rw [add_sub_cancel]; exact G)

end OWMR.Retail

namespace OWMR.Tasks

theorem fixed_proof (R : Retail) : fixed R :=
  ⟨R.fixedValue_proof,R.fixedIdentity_proof,R.neutral_proof,R.offset_proof,R.singleCap_proof,
    R.separability_proof,R.room_proof,R.localization_proof,R.capSlope_proof,R.sameReceipt_proof,
    R.strictHistory_proof,R.historyTest_proof,R.nonconstant_proof⟩

end OWMR.Tasks
