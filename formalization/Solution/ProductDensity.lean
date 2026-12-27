module

public import Solution.Ratios

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem product_density {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ ν : I → Measure X) [∀ i, IsFiniteMeasure (μ i)] [∀ i, SigmaFinite (ν i)]
    (f : I → X → ℝ) (hm : ∀ i, Measurable (f i)) (hn : ∀ i x, 0 ≤ f i x)
    (h : ∀ i, μ i = (ν i).withDensity fun x => ENNReal.ofReal (f i x)) :
    Measure.pi μ = (Measure.pi ν).withDensity
      (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  have hi (i) : Integrable (f i) (ν i) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hm i).aestronglyMeasurable
      (Eventually.of_forall (hn i))).mp
    have ht := measure_ne_top (μ i) univ
    rwa [h i,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at ht
  apply Measure.pi_eq
  intro s hs
  have ha (i) : μ i (s i) = ENNReal.ofReal (∫ x in s i, f i x ∂ν i) := by
    rw [h i,withDensity_apply _ (hs i),ofReal_integral_eq_lintegral_ofReal
      (hi i).integrableOn (Eventually.of_forall (hn i))]
  have hb (i) : Integrable (f i) ((ν i).restrict (s i)) := (hi i).integrableOn
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hb)
      (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hn i _),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  exact Finset.prod_congr rfl fun i _ => (ha i).symm

theorem density_indicator {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (h : DensityOn μ s f) (hs : MeasurableSet s) :
    μ.restrict s = volume.withDensity (fun x => ENNReal.ofReal (s.indicator f x)) := by
  rw [h.2.2, ← withDensity_indicator hs]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

variable (R : Retail) {c p β : R.Vec} {δ : ℝ} {q : Fin R.n → ℝ → ℝ}

def localPDF (c p : R.Vec) (δ : ℝ) (q : Fin R.n → ℝ → ℝ) (i : Fin R.n) : ℝ → ℝ :=
  (Ioc 0 δ).indicator (fun x => c i * x ^ (p i-1) * q i x)

def tablePDF (c p : R.Vec) (δ : ℝ) (q : Fin R.n → ℝ → ℝ) (L : ℕ)
    (x : Fin L → R.Vec) : ℝ := ∏ j, ∏ i, R.localPDF c p δ q i (x j i)

theorem localPDF_nonneg (h : R.Ratios c p β δ q) (i : Fin R.n) (x : ℝ) :
    0 ≤ R.localPDF c p δ q i x :=
  indicator_nonneg (h.2.2 i).2.2.1.2.1 _

theorem tablePDF_nonneg (h : R.Ratios c p β δ q) (L : ℕ) (x : Fin L → R.Vec) :
    0 ≤ R.tablePDF c p δ q L x :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun i _ => R.localPDF_nonneg h i _

theorem tablePDF_measurable (h : R.Ratios c p β δ q) (L : ℕ) :
    Measurable (R.tablePDF c p δ q L) := by
  have hm (i) : Measurable (R.localPDF c p δ q i) := (h.2.2 i).2.2.1.1
  unfold tablePDF
  fun_prop

theorem tablePDF_density (h : R.Ratios c p β δ q) (L : ℕ) :
    (R.shortWords L).restrict (R.smallBox L δ) =
      volume.withDensity (fun x => ENNReal.ofReal (R.tablePDF c p δ q L x)) := by
  let B := univ.pi fun _ : Fin R.n => Ioc 0 δ
  have hB : R.smallBox L δ = univ.pi fun _ : Fin L => B := by
    ext x
    simp [smallBox,B,Set.mem_pi]
  let g := fun x : R.Vec => ∏ i, R.localPDF c p δ q i (x i)
  have hm (i) : Measurable (R.localPDF c p δ q i) := (h.2.2 i).2.2.1.1
  have hg : (Measure.pi R.shortfall).restrict B =
      volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    unfold B
    rw [Measure.restrict_pi_pi]
    exact product_density _ (fun _ => volume) (R.localPDF c p δ q) hm
      (R.localPDF_nonneg h) (fun i => density_indicator (h.2.2 i).2.2.1 measurableSet_Ioc)
  rw [R.shortWords_pi, hB, Measure.restrict_pi_pi]
  exact product_density _ (fun _ => volume) (fun _ => g)
    (fun _ => by unfold g; fun_prop)
    (fun _ x => Finset.prod_nonneg fun i _ => R.localPDF_nonneg h i _)
    (fun _ => hg)

end OWMR.Retail
