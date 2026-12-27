module

public import Solution.Weak

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem tight_by_norm {X : Type} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] {S : Set (Measure X)} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ μ ∈ S, (∫⁻ x, ENNReal.ofReal ‖x‖ ∂μ) ≤ C) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((ENNReal.tendsto_nhds_zero.mp (constant_per_date hC)) ε hε)).exists
  refine ⟨Metric.closedBall (0:X) (n:ℝ),isCompact_closedBall _ _, fun μ hμ => ?_⟩
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div
    (μ := μ) (f := fun x => ENNReal.ofReal ‖x‖) (by fun_prop) (by exact_mod_cast hn.ne')
    (ENNReal.natCast_ne_top n)).trans ((ENNReal.div_le_div_right (h μ hμ) _).trans he))
  intro x hx
  have hlt : (n:ℝ) < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  simpa using ENNReal.ofReal_le_ofReal hlt.le

variable {R : Retail} {L : ℕ+} {ν : ℕ → Measure (R.Pair L)} {μ : Measure (R.Pair L)}

theorem weak_extract {N : ℕ} (hp : ∀ n ≥ N, IsProbabilityMeasure (ν n))
    (ht : IsTightMeasureSet (ν '' Ici N)) (c : ℕ → ℝ≥0∞) :
    ∃ (j : ℕ → ℕ) (μ : Measure (R.Pair L)), StrictMono j ∧ R.WeakTo (ν ∘ j) μ ∧
      Tendsto (c ∘ j) atTop (𝓝 (liminf c atTop)) := by
  obtain ⟨i,hi,hc⟩ := liminf_subsequence c
  let k := fun n => i (n+N)
  have hk : StrictMono k := hi.comp (strictMono_id.add_const N)
  have hN (n) : N ≤ k n := (Nat.le_add_left N n).trans (hi.id_le _)
  let u : ℕ → ProbabilityMeasure (R.Pair L) := fun n => ⟨ν (k n),hp _ (hN n)⟩
  have hcomp : IsCompact (closure (range u)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at *
    intro ε hε
    obtain ⟨K,hK,h⟩ := ht ε hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact h _ ⟨k n,hN n,rfl⟩
  obtain ⟨p,_,j,hj,hm⟩ := hcomp.tendsto_subseq (x := u)
    (fun n => subset_closure (mem_range_self n))
  have hck : Tendsto (c ∘ k) atTop (𝓝 (liminf c atTop)) :=
    (tendsto_add_atTop_iff_nat N).mpr hc
  exact ⟨k ∘ j,p,hk.comp hj,⟨Eventually.of_forall fun n => hp _ (hN (j n)),p.property,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm⟩,hck.comp hj.tendsto_atTop⟩

theorem WeakTo.integrable_norm (h : R.WeakTo ν μ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ᶠ k in atTop, (∫⁻ q, ENNReal.ofReal ‖q‖ ∂ν k) ≤ C) :
    Integrable (fun q => ‖q‖) μ := by
  apply (lintegral_ofReal_ne_top_iff_integrable continuous_norm.aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_nonneg _)).mp
  exact ne_top_of_le_ne_top hC ((h.lintegral continuous_norm).trans ((liminf_le_liminf hb).trans_eq (liminf_const _)))

end OWMR.Retail
