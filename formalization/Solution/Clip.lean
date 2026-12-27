module

public import Solution.ClipCompare

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ} {ξ : R.Stock L} {π π' : R.Policy L z}
  {S : Set ℝ}

theorem clip_warehouse (hc : R.Clips h ξ π π') (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    let sa := R.transformed h ξ π ω t
    let sb := R.transformed h ξ π' ω t
    let x := R.run ξ π ω t
    let y := R.run ξ π' ω t
    (R.run ξ π' ω (t+1)).1.1 - (R.run ξ π ω (t+1)).1.1 =
      R.W y.1 y.2 - R.W x.1 x.2 ∧
    R.W y.1 y.2 - R.W x.1 x.2 = ∑ i, (sb.2.1 i - sa.2.1 i) := by
  have hf (k : ℕ) : R.front (R.transformed h ξ π' ω k).1 =
      R.front (R.transformed h ξ π ω k).1 := by rw [front,front,(R.clip_state hc ω k).1]
  have hr (ρ : R.Policy L z) :
      R.front (R.transformed h ξ ρ ω (t+1)).1 =
        (∑ i, (R.transformed h ξ ρ ω (t+1)).1.1 i) - (R.run ξ ρ ω (t+1)).1.1 :=
    R.project_front h _
  have hw (ρ : R.Policy L z) :
      R.W (R.run ξ ρ ω t).1 (R.run ξ ρ ω t).2 =
        (∑ i, (R.transformed h ξ ρ ω t).2.1 i) - R.front (R.transformed h ξ ρ ω t).1 :=
    R.encode_W h _ _
  have hn := hf (t+1)
  rw [hr, hr, R.transformed_step,R.transformed_step] at hn
  simp only [nextState,Pi.add_apply,Finset.sum_add_distrib] at hn
  dsimp only
  rw [hw,hw,hf,Finset.sum_sub_distrib]
  constructor <;> linarith

theorem clipped (hh : h ∈ R.rates) (hc : R.Clips h ξ π π') (hπ : R.Admissible S ξ π) :
    R.Clipped h ξ π π' := by
  refine ⟨R.admissible_univ (R.clip_admissible hc hπ),?_,fun T =>
    lintegral_mono (fun ω => Finset.sum_le_sum (fun t _ =>
      ENNReal.ofReal_le_ofReal (R.clip_cost hh hc ω t).2))⟩
  filter_upwards [hπ, R.experiment_ae z] with ω hω hd
  intro t
  have ha := R.clip_capped hc (R.capped_encode h (hω t).1)
  have hs := R.clip_state hc ω t
  have hw := R.clip_warehouse hc ω t
  refine ⟨?_,hs.1,R.clip_p hc ω t,hs.2,R.clip_v_le hc ω t,ha.2,ha,?_,
    hw.1,hw.2,R.clip_cost hh hc ω t⟩
  · simpa only [transformed,R.order_encode] using R.clip_order hc ω t
  intro i
  refine ⟨R.clip_v hc ω t i,?_,?_⟩
  · intro hi
    have hv := ha.2 i
    rw [R.transformed_step]
    change (R.transformed h ξ π' ω t).2.1 i + _ = _
    suffices (R.transformed h ξ π' ω t).2.1 i = (R.transformed h ξ π' ω t).1.1 i by rw [this]
    apply le_antisymm hv
    rw [R.clip_v hc, min_eq_left hi.le]
    exact le_max_right _ _
  · intro hi
    have hv : 0 ≤ (R.transformed h ξ π' ω t).2.1 i := by
      rw [R.clip_v hc, min_eq_right hi]
      exact le_max_right _ _
    rw [R.transformed_step]
    exact ⟨hv,add_nonneg hv ((hd t).1 i)⟩

theorem reach_nonneg {D : ℕ → R.Vec} {r : ℕ → R.Vec}
    (hstep : ∀ t i, (r t i < 0 → r (t+1) i = r t i + D t i) ∧
      (0 ≤ r t i → 0 ≤ r (t+1) i)) (t : ℕ) (i : Fin R.n)
    (ht : -r 0 i ≤ R.cumulative D t i) : 0 ≤ r t i := by
  suffices ∀ n, r n i < 0 → r n i = r 0 i + R.cumulative D n i by
    by_contra! hn
    linarith [this t hn]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hp := lt_of_not_ge (mt (hstep n i).2 hn.not_ge)
    rw [(hstep n i).1 hp,ih hp,R.cum_step,Pi.add_apply,add_assoc]

theorem neg_le_abs_sum (x : R.Vec) (i : Fin R.n) : -x i ≤ ∑ j, |x j| :=
  (neg_le_abs _).trans (Finset.single_le_sum (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem clipping_proof : R.clippingGoal := by
  intro L h hh ξ hξ
  let c := ∑ i, |(R.project h ξ).1 i|
  obtain ⟨k,θ,hk,hθ,hm⟩ := R.geometric c 0
  refine ⟨k,θ,hk,hθ,fun targets z π hπ => ?_⟩
  obtain ⟨π',hc⟩ := R.clip_policy h ξ π
  have hc' := R.clipped hh hc hπ
  refine ⟨π',hc',R.clip_admissible hc hπ,fun n => le_trans ?_ (hm z n)⟩
  apply measure_mono_ae
  filter_upwards [hc'.2.1,R.transformed_feasible h hξ hc'.1,R.experiment_ae z] with ω hw ha hd
  intro hn hf
  apply hn
  intro j hj
  have he := R.filled_mono hd hj hf
  have hs (t : ℕ) := (hw t).2.2.2.2.2.2.2.1
  have hr : 0 ≤ (R.transformed h ξ π' ω j).1.1 :=
    fun i => R.reach_nonneg (D := ω.2) (r := fun t => (R.transformed h ξ π' ω t).1.1)
      (fun t l => ⟨(hs t l).2.1,fun h' => ((hs t l).2.2 h').2⟩) j i
      ((R.neg_le_abs_sum (R.project h ξ).1 i).trans (he.2 i))
  exact ⟨⟨(ha j).1,hr⟩,(ha j).2,fun i => ((hs j i).2.2 (hr i)).1⟩

end OWMR.Retail
