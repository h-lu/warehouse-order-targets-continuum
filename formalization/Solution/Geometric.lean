module

public import Solution.Block

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

/-- Deterministic lower bounds on time and every cumulative demand. -/
def filled (z : Seed) (c : ℝ) (m t : ℕ) : Set (z.Ω × (ℕ → R.Vec)) :=
  {ω | m ≤ t ∧ ∀ i, c ≤ R.cumulative ω.2 t i}

theorem filled_measurable (z : Seed) (c : ℝ) (m t : ℕ) :
    MeasurableSet[R.info z t] (R.filled z c m t) := by
  let s := {y : R.Vec | m ≤ t ∧ (fun _ => c) ≤ y}
  have h : MeasurableSet s := (MeasurableSet.const _).inter measurableSet_Ici
  exact h.preimage (R.cum_adapted z t)

theorem filled_mono {z : Seed} {c : ℝ} {m t u : ℕ} {ω : z.Ω × (ℕ → R.Vec)}
    (hω : ∀ k, ω.2 k ∈ R.box) (htu : t ≤ u) (h : ω ∈ R.filled z c m t) :
    ω ∈ R.filled z c m u :=
  ⟨h.1.trans htu, fun i => (h.2 i).trans (R.cum_mono hω htu i)⟩

theorem geometric (c : ℝ) (m : ℕ) :
    ∃ (k : ℕ) (θ : ℝ), 0 < k ∧ θ ∈ Ico 0 1 ∧ ∀ (z : Seed) (n : ℕ),
      R.experiment z (R.filled z c m (n*k))ᶜ ≤ ENNReal.ofReal (θ ^ n) := by
  obtain ⟨k,hk,hp⟩ := R.fullBlock_pos c m
  let s := (R.fullBlock c k)ᶜ
  have hm := (R.fullBlock_open c k).measurableSet
  have hs : R.words k s < 1 := by
    rw [show s = _ from rfl, prob_compl_eq_one_sub hm]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  let θ := (R.words k s).toReal
  have ht : θ ∈ Ico 0 1 := ⟨ENNReal.toReal_nonneg,by
    simpa [θ] using (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hs⟩
  refine ⟨k,θ,by omega,ht,fun z n => ?_⟩
  induction n with
  | zero => simpa using prob_le_one (μ := R.experiment z) (s := (R.filled z c m 0)ᶜ)
  | succ n ih =>
    rw [Nat.succ_mul]
    have hb := R.block_product (R.filled_measurable z c m (n*k)).compl hm.compl
    refine le_trans (measure_mono_ae ?_) (hb.le.trans ?_)
    · filter_upwards [R.experiment_ae z] with ω hω
      intro h
      refine ⟨fun h' => h (R.filled_mono hω (Nat.le_add_right _ _) h'), fun hw => h ?_⟩
      refine ⟨by omega, fun i => ?_⟩
      rw [R.cum_add, Pi.add_apply]
      exact (hw i).le.trans (le_add_of_nonneg_left (R.cum_nonneg hω _ i))
    · rw [pow_succ,ENNReal.ofReal_mul (pow_nonneg ht.1 _),
        show ENNReal.ofReal θ = R.words k s from ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact mul_le_mul_left ih _

end OWMR.Retail
