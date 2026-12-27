module

public import Solution.Incompatible

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem lower_by_pairs {c : ℝ≥0∞} {N f : ℕ → ℝ≥0∞} {k : ℕ}
    (he : ∀ t, N t = ∑ i ∈ Finset.range t, f i) (h : ∀ t, c+c ≤ f (t+k) + f (t+1+k)) :
    c ≤ lowerAverage N := by
  refine lower_by_shift (k := k+1) (Eventually.of_forall fun t => ?_)
  have hu (j : ℕ) (hj : j ≤ k+1) :
      ∑ i ∈ Finset.range t, f (i+j) ≤ N (t+(k+1)) := by
    rw [he]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono
      (show j+t ≤ t+(k+1) by omega)))
    rw [Finset.sum_range_add]
    exact le_add_left (Finset.sum_le_sum fun i _ => by rw [add_comm])
  have hp := Finset.sum_le_sum (s := Finset.range t) fun i _ => h i
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_add,Finset.sum_add_distrib] at hp
  have hp' : ∑ i ∈ Finset.range t, f (i+1+k) ≤ N (t+(k+1)) := by
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using hu (k+1) le_rfl
  by_contra! hn
  exact (ENNReal.add_lt_add hn hn).not_ge (hp.trans (add_le_add (hu k (Nat.le_succ _)) hp'))

theorem pair_gap {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ} {B : Set X} {ε c : ℝ} (hB : MeasurableSet B)
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, x ∈ B → ε ≤ f x + g x) :
    ENNReal.ofReal (c + ε * μ.real B / 2) + ENNReal.ofReal (c + ε * μ.real B / 2) ≤
      (ENNReal.ofReal c + ∫⁻ x, ENNReal.ofReal (f x) ∂μ) +
      (ENNReal.ofReal c + ∫⁻ x, ENNReal.ofReal (g x) ∂μ) := by
  have hn := mul_nonneg hε (measureReal_nonneg (μ := μ) (s := B))
  rw [ENNReal.ofReal_add hc (div_nonneg hn (by norm_num)),add_add_add_comm,
    ← ENNReal.ofReal_add (div_nonneg hn (by norm_num)) (div_nonneg hn (by norm_num)),add_halves,
    ENNReal.ofReal_mul hε,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    add_add_add_comm (ENNReal.ofReal c) (∫⁻ x, ENNReal.ofReal (f x) ∂μ),
    ← lintegral_add_left hf.ennreal_ofReal,← setLIntegral_const,← lintegral_indicator hB]
  apply add_le_add_right
  refine lintegral_mono_ae (h.mono fun x hx => ?_)
  by_cases hb : x ∈ B
  · rw [indicator_of_mem hb]
    exact (ENNReal.ofReal_le_ofReal (hx hb)).trans ENNReal.ofReal_add_le
  · rw [indicator_of_notMem hb]
    exact bot_le

variable (R : Retail) {h a ε : ℝ} {l : ℕ} {w : Fin (l+1) → R.Vec}

theorem regret_pospart (hh : h ∈ R.rates) (l : ℕ) (a p b : ℝ) (v : R.Vec) :
    R.regret l h a p b (v ⊔ 0) ≤ R.regret l h a p b v := by
  unfold regret allocationCost
  apply add_le_add_left
  apply sub_le_sub_right
  apply sub_le_sub_right
  apply add_le_add_right
  exact Finset.sum_le_sum fun i _ => by simpa using R.phi_clip hh i (v i) 0

theorem obstruct_signed (hh : h ∈ R.rates) (hw : R.Obstructs l h a ε w)
    (hd : 0 ≤ w (Fin.last l)) {p p' : ℝ} {v v' : R.Vec}
    (hb : p + R.X l (fun j => w j.castSucc) ≤ ∑ i, v i)
    (hb' : p' + R.X l (fun j => w j.succ) ≤ ∑ i, v' i)
    (hc : v' ≤ v + w (Fin.last l)) :
    ε ≤ R.regret l h a p (p + R.X l (fun j => w j.castSucc)) v +
      R.regret l h a p' (p' + R.X l (fun j => w j.succ)) v' := by
  refine le_trans (hw p p' (v ⊔ 0) (v' ⊔ 0) le_sup_right le_sup_right
    (hb.trans (Finset.sum_le_sum fun i _ => le_sup_left)) (hb'.trans
      (Finset.sum_le_sum fun i _ => le_sup_left)) ?_)
    (add_le_add (R.regret_pospart hh _ _ _ _ _) (R.regret_pospart hh _ _ _ _ _))
  exact sup_le (hc.trans (add_le_add_left le_sup_left _)) (add_nonneg le_sup_right hd)

end OWMR.Retail
