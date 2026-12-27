module

public import Solution.FiniteStage

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem measurable_patch {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {S : Set X} {f : X → ℝ}
    (hs : IsClosed S) (hf : LowerSemicontinuousOn f S) :
    Measurable (S.indicator f) := by
  apply measurable_of_Iic
  intro b
  have he : S.indicator f ⁻¹' Iic b =
      (S ∩ f ⁻¹' Iic b) ∪ (Sᶜ ∩ {_x : X | (0:ℝ) ≤ b}) := by
    ext x
    by_cases h : x ∈ S <;> simp [h]
  obtain ⟨C,hC,heq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf b
  rw [he,heq]
  exact (hs.measurableSet.inter hC.measurableSet).union
    (hs.measurableSet.compl.inter (MeasurableSet.const _))

variable (R : Retail) {L : ℕ+} {z : Seed} {V : R.State L → ℝ} {s : R.State L} {a : R.Action}
  {h β : ℝ} {π : R.Plan L z}

def patch (V : R.State L → ℝ) := {s | R.Reduced s}.indicator V

structure TestValue (V : R.State L → ℝ) : Prop where
  meas : Measurable (R.patch V)
  nonneg : ∀ s, R.Reduced s → 0 ≤ V s
  int : ∀ s, R.Reduced s → ∀ a, R.Allowed s a →
    Integrable (fun D => V (R.nextState s a D)) R.day

theorem patch_eq (V : R.State L → ℝ) (hs : R.Reduced s) : R.patch V s = V s :=
  indicator_of_mem hs _

theorem iter_test (hh : h ∈ R.rates) (hβ : 0 ≤ β) (T : ℕ) :
    R.TestValue (L := L) (R.iter h β T) :=
  ⟨measurable_patch (R.closed_reduced _) (R.iter_cont _ _ _).lowerSemicontinuousOn,
    fun _ hs => R.iter_nonneg hh hβ _ hs,(R.iter_stage hh hβ _).integrable⟩

theorem dp_ofReal (hv : R.TestValue V) (hh : h ∈ R.rates) (hβ : 0 ≤ β)
    (hs : R.Reduced s) (ha : R.Allowed s a) {b : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (b * R.dp h β V s a) =
      ENNReal.ofReal (b * R.cost h s a) +
        ∫⁻ D, ENNReal.ofReal (b * β * R.patch V (R.nextState s a D)) ∂R.day := by
  have hn := R.day_ae.mono fun D hD => hv.nonneg _ (R.next_reduced hs ha hD)
  rw [dp,mul_add,← mul_assoc,ENNReal.ofReal_add
    (mul_nonneg hb (R.cost_nonneg hh ha.1.1)) (mul_nonneg (mul_nonneg hb hβ)
      (integral_nonneg_of_ae hn)), ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((hv.int _ hs _ ha).const_mul _) (hn.mono
        fun _ he => mul_nonneg (mul_nonneg hb hβ) he)]
  refine congrArg (_ + ·) (lintegral_congr_ae (R.day_ae.mono fun D hD => ?_))
  dsimp only
  rw [R.patch_eq _ (R.next_reduced hs ha hD)]

theorem path_one (hv : R.TestValue V) (hh : h ∈ R.rates) (hβ : 0 ≤ β)
    (hπ : R.Follows R.Reduced R.Allowed s π) (t : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ ω, ENNReal.ofReal (b * R.dp h β V (R.path s π ω t).1
      (R.path s π ω t).2) ∂R.experiment z) =
      (∫⁻ ω, ENNReal.ofReal (b * R.cost h (R.path s π ω t).1 (R.path s π ω t).2)
        ∂R.experiment z) +
      (∫⁻ ω, ENNReal.ofReal (b * β * V (R.path s π ω (t+1)).1) ∂R.experiment z) := by
  let f := fun x : R.Pair L => fun D =>
    ENNReal.ofReal (b * β * R.patch V (R.nextState x.1 x.2 D))
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.mul (hv.meas.comp R.cont_nextState.measurable)).ennreal_ofReal
  have he := fresh_test (R.adapted_day (R.path_adapted s π t)) MeasurableSet.univ f hf
  rw [preimage_univ,Measure.restrict_univ] at he
  have he' : (∫⁻ ω, ENNReal.ofReal (b * β * V (R.path s π ω (t+1)).1) ∂R.experiment z) =
      ∫⁻ ω, ∫⁻ D, f (R.path s π ω t) D ∂R.day ∂R.experiment z := by
    refine Eq.trans (lintegral_congr_ae (hπ.mono fun ω hω => ?_)) he
    unfold f
    rw [← R.path_step,R.patch_eq _ (hω (t+1)).1]
  have hm : Measurable (fun ω => ENNReal.ofReal
      (b * R.cost h (R.path s π ω t).1 (R.path s π ω t).2)) :=
    (measurable_const.mul ((R.cont_cost h).measurable.comp (R.measurable_path s π t))).ennreal_ofReal
  rw [he',← lintegral_add_left hm]
  exact lintegral_congr_ae (hπ.mono fun ω hω => R.dp_ofReal hv hh hβ (hω t).1 (hω t).2 hb)

end OWMR.Retail
