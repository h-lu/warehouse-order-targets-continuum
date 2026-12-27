module

public import Solution.TailMoments

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem measurable_at_index {X I Y : Type} [MeasurableSpace X] [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] [MeasurableSpace Y]
    {f : I → X → Y} {τ : X → I} (hτ : Measurable τ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (τ x) x) :=
  (measurable_from_prod_countable_right (f := Function.uncurry f) hf).comp
    (hτ.prodMk measurable_id)

theorem measure_split_date {X : Type} [MeasurableSpace X] {μ : Measure X}
    {τ : X → ℕ} (hτ : Measurable τ) {s : Set X} (hs : MeasurableSet s) :
    μ s = ∑' n, μ ({x | τ x = n} ∩ s) := by
  have h : s = ⋃ n, {x | τ x = n} ∩ s := by ext x; simp
  conv_lhs => rw [h]
  exact measure_iUnion (fun i j hij => disjoint_left.mpr fun x hi hj =>
    hij ((show τ x = i from hi.1).symm.trans hj.1))
      (fun _ => (measurableSet_eq_fun hτ measurable_const).inter hs)

variable (R : Retail) {z : Seed}

theorem future_event {t : ℕ} {A : Set (z.Ω × (ℕ → R.Vec))}
    (hA : MeasurableSet[R.info z t] A) {B : Set (ℕ → R.Vec)} (hB : MeasurableSet B) :
    R.experiment z (A ∩ R.future z t ⁻¹' B) = R.experiment z A * R.stream B := by
  obtain ⟨a,ha,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  have he := (R.prior_future z t).measure_preimage (ha.prod hB).nullMeasurableSet
  rw [Measure.prod_prod, ← (R.prior_law z t).measure_preimage ha.nullMeasurableSet] at he
  exact he

theorem restart_proof : R.restartGoal := by
  intro z τ hτ
  refine ⟨hτ.1.moment, ?_⟩
  intro Y _ x hx
  let f := fun ω => (τ ω,x (τ ω) ω)
  let g := fun ω => R.future z (τ ω) ω
  have hf : Measurable f := hτ.1.1.prodMk
    (measurable_at_index hτ.1.1 (fun t => R.info_measurable (hx t)))
  have hg : Measurable g := measurable_at_index hτ.1.1 (R.measurable_future z)
  change (R.experiment z).map (fun ω => (f ω,g ω)) = ((R.experiment z).map f).prod R.stream
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply (hf.prodMk hg) (hs.prod ht), Measure.prod_prod, Measure.map_apply hf hs,
    measure_split_date hτ.1.1 ((hf.prodMk hg) (hs.prod ht)),measure_split_date hτ.1.1 (hf hs),
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  obtain ⟨A,hA,hAe⟩ := hτ.2 n
  let E := A ∩ (fun ω => (n,x n ω)) ⁻¹' s
  have hE : MeasurableSet[R.info z n] E :=
    hA.inter (hs.preimage (measurable_const.prodMk (hx n)))
  have he : {ω | τ ω = n} ∩ f ⁻¹' s =ᵐ[R.experiment z] E := by
    filter_upwards [hAe] with ω hω
    by_cases h : τ ω = n
    · simp [E,f,h,(hω.mp h)]
    · simp [E,f,h,mt hω.mpr h]
  rw [measure_congr he, ← R.future_event hE ht]
  apply measure_congr
  filter_upwards [hAe] with ω hω
  by_cases h : τ ω = n
  · simp [E,f,g,h,(hω.mp h)]
  · simp [E,h,mt hω.mpr h]

end OWMR.Retail
