module

public import Solution.LogRatio

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Asymptotics
variable (R : Retail) {c p β : R.Vec} {δ : ℝ} {q : Fin R.n → ℝ → ℝ}

theorem log_ratio_error (h : R.Ratios c p β δ q) {ε : ℝ} (he : 0 < ε) :
    ∃ η ∈ Ioc 0 δ, ∀ i, ∀ x ∈ Ioc 0 η, |Real.log (q i x) - β i*x| ≤ ε*x :=
  ratio_shrink (fun i => (h.2.2 i).2.2.2) h.2.1.1 he

theorem ratio_proof : R.ratioGoal := by
  intro c p β h
  have hc : R.Powers c p := fun i => ⟨(h i).1,(h i).2.1⟩
  choose d r hd hr ht using fun i => (h i).2.2
  let q := fun i x => 1 + β i * x + r i x
  have he (i) : (fun x => q i x - 1 - β i*x) =o[𝓝[>] 0] id := by
    refine (hr i).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    unfold q
    ring
  have h0 : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, x < d i ∧ 0 < q i x :=
    eventually_all.mpr fun i =>
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (hd i))).and
        ((log_expansion (he i)).1.eventually (lt_mem_nhds zero_lt_one))
  have h1 : ∀ᶠ x in 𝓝[>] (0:ℝ), x < R.d :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds R.d_pos)
  obtain ⟨δ,hδ,H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((h1.and h0).and (log_control he zero_lt_one))
  have hq : R.Ratios c p β δ q := by
    refine ⟨hc, ⟨hδ, (H ⟨hδ,le_rfl⟩).1.1⟩, fun i => ?_⟩
    have hi : DensityOn (R.shortfall i) (Ioc 0 δ) (fun x => c i * x ^ (p i-1) * q i x) :=
      (ht i).mono measurableSet_Ioc (fun x hx => ⟨hx.1,((H hx).1.2 i).1⟩)
    exact ⟨measurable_ratio (hc i).1 hi, fun x hx => ((H hx).1.2 i).2, hi, he i⟩
  refine ⟨δ,q,hq, ?_, fun _ hε => R.log_ratio_error hq hε⟩
  let B := ∑ i, |β i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+B, by positivity, fun i x hx => ?_⟩
  have hi : |β i| ≤ B := Finset.single_le_sum (f := fun j => |β j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ |Real.log (q i x) - β i*x| + |β i*x| := by
      simpa only [sub_add_cancel] using abs_add_le (Real.log (q i x) - β i*x) (β i*x)
    _ ≤ 1*x + B*x := add_le_add ((H hx).2 i) (by
      rw [abs_mul, abs_of_pos hx.1]; exact mul_le_mul_of_nonneg_right hi hx.1.le)
    _ = _ := (add_mul _ _ _).symm

end OWMR.Retail
