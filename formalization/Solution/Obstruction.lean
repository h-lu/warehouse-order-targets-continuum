module

public import Solution.PairCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a ε : ℝ} {z : Seed} {s : R.State L}
  {π : R.Plan L z} {Q : Measure (R.Process L)}

def receiptError (h a : ℝ) (t : ℕ) (u : R.Process L) : ℝ :=
  R.regret L h a (u t).1.2.2 (R.front (u (t+(L:ℕ))).1.1) (u (t+(L:ℕ))).1.2.1

theorem measurable_error (hh : h ∈ R.rates) (a : ℝ) (t : ℕ) :
    Measurable (R.receiptError (L := L) h a t) := by
  have hf := (measurable_pi_apply (X := fun _ : ℕ => R.Pair L × R.Vec) (t+(L:ℕ))).fst
  exact (((R.cont_cost h).measurable.comp hf).sub
    ((R.cont_m hh).measurable.comp (R.cont_front.measurable.comp hf.fst))).add
    ((((R.diff_receipt hh L).continuous.measurable).comp (measurable_pi_apply t).fst.snd.snd).sub
      measurable_const)

theorem capped_error (hh : h ∈ R.rates) (hQ : R.FreeLaw Q)
    (hcap : ∀ᵐ u ∂Q, ∀ t, (u t).1.2.1 ≤ (u t).1.1.1)
    (t : ℕ) :
    ∀ᵐ u ∂Q, R.Obstructs L h a ε (R.window ((L:ℕ)+1) t u) →
      ε ≤ R.receiptError h a t u + R.receiptError h a (t+1) u := by
  have := hQ.1.1
  have hm : MeasurePreserving (fun u => (u (t+(L:ℕ))).2) Q R.day :=
    by
      have hm' := measurePreserving_snd.comp (R.fresh_day hQ.1 (t+(L:ℕ)))
      exact hm'
  filter_upwards [hQ.2,hcap,hm.quasiMeasurePreserving.ae R.day_ae,R.free_front hQ t,
    R.free_front hQ (t+1)] with u hu hc hd he he'
  intro hw
  let w := R.window ((L:ℕ)+1) t u
  have he₂ : R.window L (t+1) u = fun j => w j.succ := by
    funext j
    unfold w window
    dsimp only [Fin.val_succ]
    rw [Nat.add_assoc,Nat.add_comm 1]
  rw [he₂] at he'
  have hle := (hu (t+(L:ℕ))).2.1.1
  have hle' := (hu (t+1+(L:ℕ))).2.1.1
  rw [he] at hle
  rw [he'] at hle'
  have hv := hc (t+1+(L:ℕ))
  rw [show t+1+(L:ℕ) = t+(L:ℕ)+1 by omega, (hu (t+(L:ℕ))).2.2] at hv
  unfold receiptError
  rw [he,he']
  apply R.obstruct_signed hh hw hd.1 hle hle'
  rw [show t+1+(L:ℕ) = t+(L:ℕ)+1 by omega]
  exact hv

theorem capped_law {s : R.State L} {π : R.Plan L z} (hπ : R.Follows R.PhysicalState R.Capped s π) :
    R.FreeLaw (R.induced s π) ∧
      ∀ᵐ u ∂R.induced s π, ∀ t, (u t).1.2.1 ≤ (u t).1.1.1 :=
  ⟨R.induced_free (hπ.mono fun _ hω t => ⟨(hω t).1,(hω t).2.1⟩),
    (R.follows_induced (R.closed_physical _) (R.closed_capped _) hπ).mono
      fun _ hu t => (hu t).2.1.2⟩

theorem obstruction_lower (hh : h ∈ R.rates) (ha : R.BestReceipt L h a)
    (hπ : R.Follows R.PhysicalState R.Capped s π)
    {O : Set (Fin ((L:ℕ)+1) → R.Vec)} (hO : MeasurableSet O) (hε : 0 ≤ ε)
    (hw : ∀ x ∈ O, R.Obstructs L h a ε x) :
    ENNReal.ofReal (R.receipt L h a + ε * (R.words ((L:ℕ)+1)).real O / 2) ≤
      lowerAverage (R.planTotal h s π) := by
  obtain ⟨hf,hc⟩ := R.capped_law hπ
  have := hf.1.1
  refine lower_by_pairs (k := L) (R.plan_sum h s π) fun t => ?_
  have hm : MeasurePreserving (R.window ((L:ℕ)+1) t) (R.induced s π) (R.words ((L:ℕ)+1)) :=
    measurePreserving_snd.comp (R.fresh_window hf.1 _ _)
  have he (k : ℕ) := ((R.receiptAccounting_proof L h hh a ha).2 _ hf k).2.2
  have hb : (R.induced s π).real (R.window ((L:ℕ)+1) t ⁻¹' O) = (R.words ((L:ℕ)+1)).real O :=
    congrArg ENNReal.toReal (hm.measure_preimage hO.nullMeasurableSet)
  rw [he t,he (t+1),← hb]
  exact pair_gap (g := R.receiptError h a (t+1)) (hO.preimage hm.measurable) hε
    (R.receipt_nonneg hh L a) (R.measurable_error hh a t)
    ((R.capped_error (a := a) (ε := ε) hh hf hc t).mono fun u hu h => hu (hw _ h))

theorem physicalBalance_proof : R.physicalBalanceGoal := by
  intro L h hh a ha
  suffices ∃ δ : ℝ, 0 ≤ δ ∧ (R.edge L < a → 0 < δ) ∧
      ∀ (s : R.State L) (z : Seed) (π : R.Plan L z), R.Follows R.PhysicalState R.Capped s π →
        ENNReal.ofReal (R.receipt L h a + δ) ≤ lowerAverage (R.planTotal h s π) by
    obtain ⟨δ,hδ,hp,hb⟩ := this
    refine ⟨δ,hδ,hp,fun ξ hξ z π hπ => ?_⟩
    obtain ⟨_,ρ,hρ,_,he⟩ := (R.simulation_proof L h hh ξ hξ z univ).1 π hπ
    rw [← (R.averages_equal hh hπ).2,← he]
    exact ⟨hb _ z ρ hρ,hb _ z ρ hρ⟩
  by_cases he : R.edge L < a
  · obtain ⟨_,_,_,_,_,_,_,ε,O,hε,hO,_,hpos,hw⟩ := R.incompatible_proof L L.pos h hh a ha he
    have hd := div_pos (mul_pos hε (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _))) zero_lt_two
    exact ⟨_,hd.le,fun _ => hd,fun _ _ _ hπ => R.obstruction_lower hh ha hπ
      hO.measurableSet hε.le hw⟩
  · refine ⟨0,le_rfl,fun h => (he h).elim,fun s z π hπ => ?_⟩
    rw [add_zero]
    exact R.free_lower hh ha (hπ.mono fun _ hω t => ⟨(hω t).1,(hω t).2.1⟩)

end OWMR.Retail
