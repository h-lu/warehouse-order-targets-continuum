module

public import Solution.DirichletShift

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open Dirichlet
variable (R : Retail) {L : ℕ}

abbrev Entry (L : ℕ) := Fin L × Fin R.n

def tableWeight (c p : R.Entry L → ℝ) (x : Fin L → R.Vec) : ℝ :=
  (R.d - R.X L x) * ∏ a, c a * x a.1 a.2 ^ (p a - 1)

theorem ae_nonzero (L : ℕ) :
    ∀ᵐ x : Fin L → R.Vec ∂volume, ∀ j i, x j i ≠ 0 := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
  exact ((Measure.quasiMeasurePreserving_eval (fun _ : Fin R.n => volume (α := ℝ)) i).comp
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin L => volume) j)).ae (ae_avoid 0)

theorem simplex_ae (L : ℕ) :
    ∀ᵐ x ∂volume.restrict (R.simplex L), x ∈ R.simplex L ∧ ∀ j i, 0 < x j i := by
  filter_upwards [ae_restrict_mem (R.measurable_simplex L), ae_restrict_of_ae (R.ae_nonzero L)]
    with x hx hn
  exact ⟨hx, fun j i => lt_of_le_of_ne (hx.1 j i) (Ne.symm (hn j i))⟩

@[fun_prop] theorem measurable_tableWeight (c p : R.Entry L → ℝ) :
    Measurable (R.tableWeight c p) := by
  unfold tableWeight
  fun_prop

theorem table_nonneg {c : R.Entry L → ℝ} (hc : ∀ a, 0 < c a) (p : R.Entry L → ℝ)
    {x : Fin L → R.Vec} (hx : x ∈ R.simplex L) : 0 ≤ R.tableWeight c p x :=
  mul_nonneg (sub_nonneg.mpr hx.2) (Finset.prod_nonneg fun a _ =>
    mul_nonneg (hc a).le (Real.rpow_nonneg (hx.1 a.1 a.2) _))

theorem table_kernel (c p : R.Entry L → ℝ) :
    (R.simplex L).indicator (fun x => ENNReal.ofReal (R.tableWeight c p x)) =ᵐ[volume]
      fun x => kernel c p 2 R.d (Function.uncurry x) := by
  filter_upwards [R.ae_nonzero L] with x hn
  have hs : (∑ a : R.Entry L, Function.uncurry x a) = R.X L x :=
    Fintype.sum_prod_type _
  have hr : Function.uncurry x ∈ region R.d ↔ x ∈ R.simplex L ∧ R.X L x < R.d := by
    unfold region
    simp only [mem_ofPred_eq,hs]
    exact ⟨fun h => ⟨⟨fun j i => (h.1 (j,i)).le, h.2.le⟩,h.2⟩,
      fun h => ⟨fun a => lt_of_le_of_ne (h.1.1 a.1 a.2) (Ne.symm (hn a.1 a.2)),h.2⟩⟩
  by_cases hx : x ∈ R.simplex L
  · rw [indicator_of_mem hx]
    rcases hx.2.eq_or_lt with he|he
    · rw [kernel, indicator_of_notMem (mt hr.mp fun h => he.not_lt h.2)]
      simp [tableWeight, he]
    · rw [kernel, indicator_of_mem (hr.mpr ⟨hx,he⟩), hs,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rfl
  · rw [indicator_of_notMem hx, kernel, indicator_of_notMem (mt hr.mp fun h => hx h.1)]

theorem table_integral {c p : R.Entry L → ℝ} (hc : ∀ a, 0 < c a) (hp : ∀ a, 0 < p a) :
    (∫ x in R.simplex L, R.tableWeight c p x) = mass c p R.d := by
  have hm := (R.measurable_tableWeight c p).aestronglyMeasurable
    (μ := volume.restrict (R.simplex L))
  have h := (uncurry_preserves (fun (_ : Fin L) (_ : Fin R.n) => volume)).lintegral_comp
    (measurable_kernel c p 2 R.d)
  rw [integral_eq_lintegral_of_nonneg_ae ((R.simplex_ae L).mono fun _ hx =>
    R.table_nonneg hc p hx.1) hm, ← lintegral_indicator (R.measurable_simplex L),
    lintegral_congr_ae (R.table_kernel c p)]
  erw [h, kernel_integral _ _ hc hp (by norm_num : (0:ℝ) < 2) _ R.d_pos]
  exact ENNReal.toReal_ofReal (mass_pos hc hp R.d_pos).le

end OWMR.Retail
