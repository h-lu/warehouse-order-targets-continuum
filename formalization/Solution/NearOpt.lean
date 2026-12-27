module

public import Solution.TwoWindows

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ} {h a : ℝ}

@[fun_prop] theorem cont_allocation (h : ℝ) :
    Continuous (fun x : ℝ × R.Vec => R.allocationCost h x.1 x.2) := by
  unfold allocationCost
  fun_prop

theorem receipt_subseq (hL : 0 < L) (hh : h ∈ R.rates) (ha : R.BestReceipt L h a)
    {p δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hp : ∀ n, R.receipt L h (p n) - R.receipt L h a ≤ δ n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 a) := by
  obtain ⟨M,hM⟩ := hδ.bddAbove_range
  obtain ⟨K,hK,hk⟩ := mem_cocompact.mp (((R.receipt_analysis L hL h hh).2.1).eventually
    (eventually_gt_atTop (M + R.receipt L h a)))
  have hpk (n : ℕ) : p n ∈ K := by
    by_contra hn
    exact (show M + R.receipt L h a < R.receipt L h (p n) from hk hn).not_ge
      (sub_le_iff_le_add.mp ((hp n).trans (hM (mem_range_self n))))
  obtain ⟨x,_,φ,hφ,hx⟩ := hK.tendsto_subseq hpk
  have hg := (R.diff_receipt hh L).continuous.continuousAt.tendsto.comp hx
  have h := le_of_tendsto_of_tendsto' (hg.sub_const (R.receipt L h a))
    (hδ.comp hφ.tendsto_atTop) (fun n => hp (φ n))
  have he := (ha x).2 (le_antisymm (sub_nonpos.mp h) (ha x).1)
  exact ⟨φ,hφ,he ▸ hx⟩

theorem allocation_subseq (hh : h ∈ R.rates) {b δ : ℕ → ℝ} {B : ℝ}
    {v : ℕ → R.Vec} (hb : Tendsto b atTop (𝓝 B)) (hδ : Tendsto δ atTop (𝓝 0))
    (hv : ∀ n, 0 ≤ v n ∧ b n ≤ ∑ i, v n i)
    (hc : ∀ n, R.allocationCost h (b n) (v n) - R.m h (b n) ≤ δ n) :
    ∃ (v₀ : R.Vec) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀) ∧
      R.Split h B v₀ := by
  let γ := min h R.Pmin
  have hγ : 0 < γ := lt_min hh.1 R.Pmin_pos
  have hm := (R.cont_m hh).continuousAt.tendsto.comp hb
  obtain ⟨C,hC⟩ := ((hδ.add hm).add_const (γ * R.U h)).bddAbove_range
  have hvb (n : ℕ) : v n ∈ Icc (0:R.Vec) (fun _ => C / γ) := by
    refine ⟨(hv n).1,fun i => (le_div_iff₀' hγ).mpr ?_⟩
    have hs := R.growth_lower hh (hv n).2
    have hv' := (R.coord_le_sum (hv n).1 i).trans
      (le_add_of_nonneg_left (sub_nonneg.mpr (hv n).2))
    refine (mul_le_mul_of_nonneg_left hv' hγ.le).trans (hs.trans ?_)
    exact (add_le_add_left (sub_le_iff_le_add.mp (hc n)) _).trans (hC (mem_range_self n))
  obtain ⟨v₀,h₀,φ,hφ,hv'⟩ := isCompact_Icc.tendsto_subseq hvb
  have hb' := hb.comp hφ.tendsto_atTop
  have hle := le_of_tendsto_of_tendsto' hb'
    ((show Continuous (fun v : R.Vec => ∑ i, v i) by fun_prop).continuousAt.tendsto.comp hv')
    (fun n => (hv (φ n)).2)
  have hf := (R.cont_allocation h).continuousAt.tendsto.comp (hb'.prodMk_nhds hv')
  have hg := le_of_tendsto_of_tendsto' (hf.sub (hm.comp hφ.tendsto_atTop))
    (hδ.comp hφ.tendsto_atTop) (fun n => hc (φ n))
  exact ⟨v₀,φ,hφ,hv',h₀.1,hle,le_antisymm (sub_nonpos.mp hg) (R.m_le hh hle)⟩

theorem regret_subseq (hL : 0 < L) (hh : h ∈ R.rates) (ha : R.BestReceipt L h a)
    {p x δ : ℕ → ℝ} {X : ℝ} {v : ℕ → R.Vec}
    (hx : Tendsto x atTop (𝓝 X)) (hδ : Tendsto δ atTop (𝓝 0))
    (hv : ∀ n, 0 ≤ v n ∧ p n + x n ≤ ∑ i, v n i)
    (hc : ∀ n, R.regret L h a (p n) (p n + x n) (v n) ≤ δ n) :
    ∃ (v₀ : R.Vec) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 v₀) ∧
      R.Split h (a+X) v₀ := by
  obtain ⟨φ,hφ,hp⟩ := R.receipt_subseq (p := p) hL hh ha hδ fun n =>
    (le_add_of_nonneg_left (sub_nonneg.mpr (R.m_le hh (hv n).2))).trans (hc n)
  obtain ⟨v₀,ψ,hψ,ht,hs⟩ := R.allocation_subseq (v := v ∘ φ) hh
    (hp.add (hx.comp hφ.tendsto_atTop)) (hδ.comp hφ.tendsto_atTop)
    (fun n => hv (φ n)) (fun n =>
      (le_add_of_nonneg_right (sub_nonneg.mpr (ha (p (φ n))).1)).trans (hc (φ n)))
  exact ⟨v₀,φ ∘ ψ,hφ.comp hψ,ht,hs⟩

end OWMR.Retail
