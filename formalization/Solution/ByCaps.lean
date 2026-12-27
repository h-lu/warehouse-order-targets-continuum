module

public import Solution.CapCases

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e a β : ℝ} {V U : R.State L → ℝ}
  {ζ : Tail L} {F : ℕ → R.State L → ℝ}

theorem SmallOffset.caps_step (H : R.SmallOffset L h r e)
    (hc : ContinuousOn U (R.fixedSet L (R.edge L + e)))
    (P : R.FStep h (R.edge L + e) 1 U V) (S : R.Detailed (R.edge L + e) e V) :
    R.ByCaps (R.edge L + e) e U := by
  have hE := R.all_nonneg H.nonneg
  refine ⟨fun ζ hζ => ⟨fun v hv => ?_,fun i x hx => ?_⟩,fun ζ hz i x hx => ?_⟩
  · let g := fun v D => U (R.fixedNext (R.edge L + e) ζ v D)
    have hi : ∀ v, 0 ≤ v → Integrable (g v) R.day :=
      fun _ => H.expectation_int hc hζ
    have hj (i : Fin R.n) := hi _ (R.one_nonneg H.nonneg i (hv i))
    let f := fun i D => g (R.atOne e i (v i)) D - g (R.allAt e) D
    have hu : (∫ D, g v D - g (R.allAt e) D ∂R.day) = ∫ D, ∑ i, f i D ∂R.day :=
      integral_congr_ae (R.day_ae.mono fun _ hd => (H.cap_cases P S hζ hd).sum _ hv)
    rw [integral_sub (hi _ hv) (hi _ hE),
      integral_finsetSum _ (f := f) (fun i _ => (hj i).sub (hi _ hE))] at hu
    exact hu.trans (Finset.sum_congr rfl fun i _ => integral_sub (hj i) (hi _ hE))
  · exact integral_congr_ae (R.day_ae.mono fun _ hd => (H.cap_cases P S hζ hd).flat i x hx)
  · exact integral_congr_ae (R.day_ae.mono fun _ hd =>
      H.dormant_caps P S hz hd (R.one_nonneg H.nonneg i hx))

theorem SmallOffset.iter_caps (H : R.SmallOffset L h r e) (hβ : 0 ≤ β) (n : ℕ) :
    R.Detailed (R.edge L + e) e (R.fixedIter (L := L) h (R.edge L + e) β n) := by
  have hs := R.iter_shape H.rate H.coord hβ
  induction n with
  | zero =>
    refine ⟨hs 0,fun _ _ => CapForm.constant H.nonneg ?_,fun _ _ _ _ _ => ?_⟩
    · simp [continuation,fixedIter]
    · simp [continuation,fixedIter]
  | succ n ih =>
    exact ⟨hs (n+1),H.caps_step (hs _).cont
      (R.fixed_iter_step h β H.coord n).scaled (ih.scale hβ)⟩

theorem ByCaps.limit (he : 0 ≤ e) (hf : ∀ n, R.ByCaps a e (F n)) (ht : ∀ ζ ∈ R.generated L a,
    ∀ v, 0 ≤ v → Tendsto (fun n => R.continuation a (F n) ζ v) atTop
      (𝓝 (R.continuation a V ζ v))) : R.ByCaps a e V := by
  have hE := R.all_nonneg he
  refine ⟨fun ζ hζ => ⟨fun v hv => ?_,fun i x hx => ?_⟩,fun ζ hz i x hx => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq ((ht _ hζ _ hv).sub (ht _ hζ _ hE))
      (tendsto_finsetSum _ (fun i _ =>
        (ht _ hζ _ (R.one_nonneg he i (hv i))).sub (ht _ hζ _ hE)))
      (Eventually.of_forall fun n => ((hf n).form _ hζ).sum v hv)
  · exact tendsto_nhds_unique_of_eventuallyEq (ht _ hζ _ (R.one_nonneg he i (he.trans hx)))
      (ht _ hζ _ hE) (Eventually.of_forall fun n => ((hf n).form _ hζ).flat i x hx)
  · exact tendsto_nhds_unique_of_eventuallyEq (ht _ hz.generated _ (R.one_nonneg he i hx))
      (ht _ hz.generated _ hE) (Eventually.of_forall fun n => (hf n).dormant _ hz i x hx)

end OWMR.Retail
