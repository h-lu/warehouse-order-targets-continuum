module

public import Solution.PhysicalOccupation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem select_limsup {c : ℝ≥0∞} {f : ℕ → ℕ → ℝ≥0∞}
    (h : Tendsto (fun k => limsup (f k) atTop) atTop (𝓝 c)) :
    ∃ T : ℕ → ℕ, (∀ k, k+1 ≤ T k) ∧ Tendsto (fun k => f k (T k)) atTop (𝓝 c) := by
  let _ := TopologicalSpace.metrizableSpaceMetric ℝ≥0∞
  obtain ⟨ε,_,hε,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (k : ℕ) : ∃ t ≥ k+1, dist (limsup (f k) atTop) (f k t) < ε k := by
    obtain ⟨j,hj,hc⟩ := limsup_subsequence (f k)
    obtain ⟨n,hn,he⟩ := ((hj.tendsto_atTop.eventually (eventually_ge_atTop (k+1))).and
      (hc.eventually (Metric.ball_mem_nhds _ (hε k)))).exists
    exact ⟨j n,hn,by rw [dist_comm]; exact he⟩
  choose T hT he using hex
  exact ⟨T,hT,h.congr_dist (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ht (fun _ => dist_nonneg) (fun k => (he k).le))⟩

variable (R : Retail) {L : ℕ+} {h : ℝ} {ξ : R.Stock L} {J : ℕ} {z : Seed}

theorem gJ_le_value {S : Finset ℝ} (hS : S.card ≤ J) : R.gJ h J ξ ≤ R.value h ξ S := by
  unfold gJ
  exact sInf_le ⟨S,hS,rfl⟩

theorem value_le_N {S : Set ℝ} {π : R.Policy L z} (hπ : R.Admissible S ξ π) (h : ℝ) :
    R.value h ξ S ≤ upperAverage (R.N h ξ π) := by
  unfold value
  exact sInf_le ⟨z,π,hπ,rfl⟩

theorem gJ_le_edge (hh : h ∈ R.rates) (hJ : 1 ≤ J) (hξ : R.Valid ξ) :
    R.gJ h J ξ ≤ ENNReal.ofReal (R.receipt L h (R.edge L)) := by
  obtain ⟨z,π,hπ,_,hc⟩ := R.fit_proof L h hh (R.edge L) le_rfl
  refine (R.gJ_le_value (S := {R.U h - R.edge L}) (by simpa using hJ)).trans ?_
  rw [Finset.coe_singleton]
  exact (R.value_le_N (R.safe_admissible hξ hπ) h).trans_eq (hc ξ hξ).1

theorem lists_approx {x : ℝ≥0∞} (hx : R.gJ h J ξ < x) :
    ∃ (S : Finset ℝ) (z : Seed) (π : R.Policy L z), S.card ≤ J ∧ R.Admissible S ξ π ∧
      upperAverage (R.N h ξ π) < x := by
  obtain ⟨_,⟨S,hS,rfl⟩,hl⟩ := sInf_lt_iff.mp hx
  obtain ⟨_,⟨z,π,hπ,rfl⟩,he⟩ := sInf_lt_iff.mp hl
  exact ⟨S,z,π,hS,hπ,he⟩

theorem listSequence_proof : R.listSequenceGoal := by
  intro L h hh J hJ ξ hξ
  have hf := (R.gJ_le_edge hh hJ hξ).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨ε,_,hε,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose S z π hs hp hv using fun k => R.lists_approx (ENNReal.lt_add_right hf.ne
    (ENNReal.ofReal_pos.mpr (hε k)).ne')
  have hlim : Tendsto (fun k => upperAverage (R.N h ξ (π k))) atTop (𝓝 (R.gJ h J ξ)) := by
    have hu := (ENNReal.tendsto_ofReal ht).const_add (R.gJ h J ξ)
    rw [ENNReal.ofReal_zero,add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun k => (R.gJ_le_value (hs k)).trans (R.value_le_N (hp k) h)) (fun k => (hv k).le)
  obtain ⟨T,hT,hv'⟩ := select_limsup (f := fun k t => R.N h ξ (π k) t / t) hlim
  exact ⟨hf,S,z,π,T,fun k => ⟨hs k,hp k,hT k,(hv k).trans_le le_top⟩,hlim,hv'⟩

end OWMR.Retail
