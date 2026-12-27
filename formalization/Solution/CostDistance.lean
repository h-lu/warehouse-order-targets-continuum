module

public import Solution.PathBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a b : R.Action} {h δ : ℝ}

theorem phi_distance (hh : h ∈ R.rates) (i : Fin R.n) {x y : ℝ}
    (hx : 0 ≤ x) (hd : x - y ≤ δ) (hδ : 0 ≤ δ) :
    R.phi h i x ≤ R.phi h i y + (R.P i + R.Hmin) * δ := by
  have he : x ≤ y + δ := by linarith
  exact ((R.phi_strict i hh).monotoneOn hx (hx.trans he) he).trans
    ((R.phi_inc_bound _ _ _ hδ).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (add_le_add_right hh.2 _) hδ) _))

theorem cost_distance (hh : h ∈ R.rates) (hδ : 0 ≤ δ) (ha : 0 ≤ a.1) (hb : 0 ≤ b.1)
    (hf : |R.front s - R.front t| ≤ δ) (hv : ∀ i, |a.1 i - b.1 i| ≤ δ) :
    |R.cost h s a - R.cost h t b| ≤ R.slope R.Hmin * δ := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    R.phi_distance hh i (ha i) (abs_sub_le_iff.mp (hv i)).1 hδ
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    R.phi_distance hh i (hb i) (abs_sub_le_iff.mp (hv i)).2 hδ
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h₁ h₂
  have ht := mul_le_mul_of_nonneg_right hh.2 hδ
  have ht₁ := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hf).1 hh.1.le
  have ht₂ := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hf).2 hh.1.le
  unfold cost allocationCost slope
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem adjusted_free (ha : R.Allowed s a) : R.adjust s a = a := by
  have he : (fun i => min (a.1 i) (s.1 i)) = a.1 := funext fun i => min_eq_left (ha.1.2 i)
  simp [adjust,refill,he,topUp,max_eq_right (sub_nonpos.mpr ha.1.1.1),min_eq_left ha.1.1.2]

theorem adjusted_cut (ha : R.Allowed s a) (ht : R.Reduced t)
    (hd : ∀ i, s.1 i - t.1 i ≤ δ) (hδ : 0 ≤ δ)
    (hf : R.front t - R.front s ≤ δ) (i : Fin R.n) :
    |a.1 i - (R.adjust t a).1 i| ≤ (1 + (R.n:ℝ)) * δ := by
  let u := fun j => min (a.1 j) (t.1 j)
  have hp := R.adjust_spec ht (a := a) ha.2
  have hc (j) : a.1 j - u j ≤ δ := by
    unfold u
    rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith [ha.1.2 j,hd j])
  have he : (∑ j, a.1 j) - ∑ j, u j ≤ R.n * δ := by
    rw [← Finset.sum_sub_distrib]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hc j
  have hl : (R.adjust t a).1 i - u i ≤ (1+(R.n:ℝ))*δ := by
    apply (Finset.single_le_sum (f := fun j => (R.adjust t a).1 j - u j)
      (s := Finset.univ) (fun j _ => sub_nonneg.mpr (hp.2.1 j)) (Finset.mem_univ i)).trans
    rw [Finset.sum_sub_distrib,hp.2.2,sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left (by positivity)) (by linarith [ha.1.1.1])
  have h1 : u i ≤ (R.adjust t a).1 i := hp.2.1 i
  have h2 : u i ≤ a.1 i := min_le_left _ _
  exact abs_sub_le_iff.mpr ⟨by linarith [hc i,mul_nonneg (Nat.cast_nonneg R.n (α := ℝ)) hδ],
    by linarith⟩

end OWMR.Retail
