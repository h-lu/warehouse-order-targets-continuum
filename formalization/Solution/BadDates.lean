module

public import Solution.WeakLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem initial_average {p : ℕ → ℝ≥0∞} {a : ℝ≥0∞} {t : ℕ} (hp : ∀ i, p i ≤ 1)
    (ha : ∀ i ≥ t, p i ≤ a) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, p i) / n ≤ t / (n:ℝ≥0∞) + a := by
  have hs := Finset.sum_le_sum_of_subset (f := p) (Finset.range_mono (Nat.le_add_left n t))
  rw [Finset.sum_range_add] at hs
  have h := hs.trans (add_le_add (Finset.sum_le_sum fun i _ => hp i)
    (Finset.sum_le_sum fun i _ => ha (t+i) (Nat.le_add_right _ _)))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  refine (ENNReal.div_le_div_right h _).trans ?_
  rw [ENNReal.add_div,mul_comm, ENNReal.mul_div_cancel_right
    (show (n:ℝ≥0∞) ≠ 0 by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)]

variable (R : Retail) {L : ℕ+} {z : Seed} {ξ : R.Stock L} {h : ℝ} {π ρ : R.Policy L z}

theorem transformed_marginal (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) (t : ℕ) :
    R.marginal (R.transformedLaw h ξ π) t =
      (R.experiment z).map (fun ω => R.transformed h ξ π ω t) :=
  Measure.map_map (measurable_pi_apply t).fst
    (R.record_map (f := R.transformed h ξ π) (R.transformed_adapted h ξ π))

theorem transformed_capped (h : ℝ) (hξ : R.Valid ξ) (hπ : R.Admissible univ ξ π) :
    R.CappedLaw (R.transformedLaw h ξ π) ∧
      R.processCost h (R.transformedLaw h ξ π) = R.M h ξ π := by
  obtain ⟨ρ,he⟩ := R.simulate h ξ π
  have hf : R.Follows R.PhysicalState R.Capped (R.project h ξ) ρ := by
    filter_upwards [R.transformed_feasible h hξ hπ] with ω hω
    rwa [he]
  have hq : R.transformedLaw h ξ π = R.induced (R.project h ξ) ρ :=
    congrArg (fun f => (R.experiment z).map f) (by simp only [he])
  rw [hq, R.equal_totals h (fun ω => (he ω).symm)]
  exact ⟨R.capped_law hf,funext fun t => (R.plan_sum h (R.project h ξ) ρ t).symm⟩

theorem clipped_bad (hξ : R.Valid ξ) (hc : R.Clipped h ξ π ρ) (t : ℕ) :
    R.marginal (R.transformedLaw h ξ ρ) t (R.graph L)ᶜ ≤
      R.experiment z (R.filled z (∑ i, |(R.project h ξ).1 i|) 0 t)ᶜ := by
  rw [R.transformed_marginal,Measure.map_apply (R.measurable_transformed _ _ _ _)
    (show MeasurableSet (R.graph L)ᶜ from (R.closed_reduced_graph L).measurableSet.compl)]
  apply measure_mono_ae
  filter_upwards [hc.2.1,R.transformed_feasible h hξ hc.1] with ω hw hs
  intro hn hf
  apply hn
  have hv (j : ℕ) := (hw j).2.2.2.2.2.2.2.1
  have hr : 0 ≤ (R.transformed h ξ ρ ω t).1.1 :=
    fun i => R.reach_nonneg (D := ω.2) (r := fun j => (R.transformed h ξ ρ ω j).1.1)
      (fun j l => ⟨(hv j l).2.1,fun h' => ((hv j l).2.2 h').2⟩) t i
      ((R.neg_le_abs_sum (R.project h ξ).1 i).trans (hf.2 i))
  exact ⟨⟨(hs t).1,hr⟩,(hs t).2,fun i => ((hv t i).2.2 (hr i)).1⟩

theorem clipped_outside (hξ : R.Valid ξ) {z : ℕ → Seed} {π ρ : (k : ℕ) → R.Policy L (z k)}
    (hc : ∀ k, R.Clipped h ξ (π k) (ρ k)) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun k => R.occupation (H k) (R.transformedLaw h ξ (ρ k)) (R.graph L)ᶜ)
      atTop (𝓝 0) := by
  let c := ∑ i, |(R.project h ξ).1 i|
  obtain ⟨b,θ,_,hθ,hb⟩ := R.geometric c 0
  have ht := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1 hθ.2)
  rw [ENNReal.ofReal_zero] at ht
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hm := tendsto_retained L hH
  have hx := ((constant_per_date (ENNReal.natCast_ne_top (n*b))).comp hm).add_const
    (ENNReal.ofReal (θ^n))
  rw [zero_add] at hx
  filter_upwards [hm.eventually (eventually_gt_atTop 0),hx.eventually (gt_mem_nhds hn)]
    with k hk hl
  have := (R.transformed_fresh h ξ (ρ k)).1
  rw [R.occ_apply]
  refine le_trans (initial_average (t := n*b) (fun _ => prob_le_one) ?_ hk) hl.le
  intro i hi
  refine le_trans (R.clipped_bad hξ (hc k) _) (le_trans (measure_mono_ae ?_) (hb (z k) n))
  filter_upwards [R.experiment_ae (z k)] with ω hw
  exact fun hv hf => hv (R.filled_mono hw (by omega) hf)

end OWMR.Retail
