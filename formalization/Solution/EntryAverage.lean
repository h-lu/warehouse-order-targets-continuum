module

public import Solution.GridEnvelope

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {h : ℝ} {C : R.Control L} {J N T k t : ℕ}
  {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
  {F : R.State L → (ℕ → R.Vec) → R.Process L}
  {c b : ℝ} {S : Set (R.State L)} {τ : z.Ω × (ℕ → R.Vec) → ℕ}

namespace ChargeBound
variable (H : R.ChargeBound h c b S F)
include H

theorem restart {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (A : R.AdaptedPath F) (x : Ω → ℕ × R.State L) (D : Ω → ℕ → R.Vec)
    (hx : Measurable x) (hd : Measurable D)
    (he : ν.map (fun ω => (x ω,D ω)) = (ν.map x).prod R.stream)
    (hs : ∀ᵐ ω ∂ν, (x ω).2 ∈ S) (n : ℕ) :
    (∫⁻ ω, R.pathCharge h (F (x ω).2 (D ω)) n ∂ν) ≤
      (n:ℝ≥0∞) * ENNReal.ofReal c + ENNReal.ofReal b := by
  let f := fun p : (ℕ × R.State L) × (ℕ → R.Vec) => R.pathCharge h (F p.1.2 p.2) n
  have hm : Measurable f := (A.meas_charge h n).comp
    (f := fun p : (ℕ × R.State L) × (ℕ → R.Vec) => (p.1.2,p.2))
    (measurable_fst.snd.prodMk measurable_snd)
  change (∫⁻ ω, f (x ω,D ω) ∂ν) ≤ _
  rw [← lintegral_map hm (hx.prodMk hd),he,lintegral_prod f hm.aemeasurable,
    lintegral_map hm.lintegral_prod_right hx]
  refine le_trans (lintegral_mono_ae (g := fun _ => (n:ℝ≥0∞) * ENNReal.ofReal c + ENNReal.ofReal b)
    (hs.mono fun _ hw => H _ hw n)) (by simp)

theorem after (A : R.AdaptedPath F) (hh : h ∈ R.rates)
    (hπ : R.Admissible univ ξ π) (ht : R.EntryDate z τ)
    (hi : (∫⁻ ω, ∑ j ∈ Finset.range (τ ω), ENNReal.ofReal
      (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2) ∂R.experiment z) < ⊤)
    (he : let x := fun ω => (τ ω,(R.transformed h ξ π ω (τ ω)).1)
      (R.experiment z).map (fun ω => (x ω,R.future z (τ ω) ω)) =
        ((R.experiment z).map x).prod R.stream)
    (hs : ∀ᵐ ω ∂R.experiment z,
      let u := R.transformed h ξ π ω
      (u (τ ω)).1 ∈ S ∧ ∀ j, u (τ ω+j) = (F (u (τ ω)).1 (R.future z (τ ω) ω) j).1) :
    upperAverage (R.N h ξ π) ≤ ENNReal.ofReal c := by
  let x := fun ω => (τ ω,(R.transformed h ξ π ω (τ ω)).1)
  let D := fun ω => R.future z (τ ω) ω
  have hx : Measurable x := ht.1.1.prodMk (measurable_at_index ht.1.1
    (fun t => R.info_measurable (R.transformed_adapted h ξ π t).fst))
  have hd : Measurable D := measurable_at_index ht.1.1 (R.measurable_future z)
  let fee := ∫⁻ ω, ∑ j ∈ Finset.range (τ ω), ENNReal.ofReal
    (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2) ∂R.experiment z
  have hf : ENNReal.ofReal b + fee ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hi.ne⟩
  rw [← (R.averages_equal hh hπ).1]
  refine le_trans (shift_averages (M := R.M h ξ π) (N := fun n => (n:ℝ≥0∞)*ENNReal.ofReal c)
    (k := 0) hf (Eventually.of_forall fun n => ?_)).1 (constant_total _).limsup_eq.le
  have hr := H.restart A x D hx hd he (hs.mono fun _ hw => hw.1) n
  have hm : Measurable (fun ω => R.pathCharge h (F (x ω).2 (D ω)) n) :=
    (A.meas_charge h n).comp (f := fun ω => ((x ω).2,D ω)) (hx.snd.prodMk hd)
  rw [Nat.add_zero,← add_assoc]
  refine le_trans ?_ (add_le_add_left hr fee)
  unfold fee
  rw [← lintegral_add_left hm]
  apply lintegral_mono_ae
  filter_upwards [hs] with ω hw
  refine (Finset.sum_le_sum_of_subset (f := fun j => ENNReal.ofReal
    (R.shifted h (R.run ξ π ω j).1 (R.run ξ π ω j).2))
    (Finset.range_mono (Nat.le_add_left n (τ ω)))).trans ?_
  rw [Finset.sum_range_add,add_comm]
  apply add_le_add_left
  refine Finset.sum_le_sum fun j _ => ENNReal.ofReal_le_ofReal ?_
  rw [R.shifted_cost]
  change R.cost h (R.transformed h ξ π ω (τ ω+j)).1 (R.transformed h ξ π ω (τ ω+j)).2 ≤ _
  rw [hw.2 j]

end ChargeBound
end OWMR.Retail
