module

public import Solution.Shadow

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem BlockTail.delay_integrable {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {τ : X → ℕ} (ht : BlockTail μ τ) (l : ℕ) (B C : ℝ) :
    Integrable (fun x => ((τ x : ℝ)+l) * (B + C * ((τ x : ℝ)+l))) μ := by
  have h1 : Integrable (fun x => (τ x:ℝ)) μ := by simpa using ht.moment 1
  have h2 := ht.moment 2
  convert ((h2.const_mul C).add (h1.const_mul (B+2*l*C))).add
    (integrable_const ((l:ℝ)*(B+C*l))) using 1
  ext x
  simp only [Pi.add_apply]
  ring

theorem sum_delay_bound {f g : ℕ → ℝ≥0∞} {K : ℝ≥0∞} {d l : ℕ}
    (hp : ∑ t ∈ Finset.range d, g t ≤ K) (he : ∀ t, g (d+t) = f (l+t)) (N : ℕ) :
    ∑ t ∈ Finset.range N, g t ≤ (∑ t ∈ Finset.range (N+l), f t) + K := by
  refine (Finset.sum_le_sum_of_subset (f := g)
    (Finset.range_mono (Nat.le_add_left N d))).trans ?_
  rw [Finset.sum_range_add,Nat.add_comm N l,Finset.sum_range_add,add_comm _ K]
  exact add_le_add hp (le_add_left (Finset.sum_le_sum fun t _ => (he t).le))

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {x y : ℕ → R.Pair L} {T : ℕ} {h : ℝ}

theorem Shadows.before (hs : R.Shadows D T x y) {t : ℕ} (ht : t < T+(L:ℕ)) :
    R.back (y 0).1 ≤ R.front (y t).1 := by
  rcases lt_or_ge t (L:ℕ) with h|h
  · rw [R.front_initial hs.stepY h]
    exact (R.back_le_at hs.valid _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ => R.sum_nonneg (hs.box j).1))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm (L:ℕ) k,R.front_shift hs.stepY,hs.skipped k (by omega)]
  exact (le_add_of_nonneg_right (R.sum_nonneg (R.cum_nonneg hs.box k))).trans
    (le_add_of_nonneg_right (R.X_mem _ (fun j => hs.box _)).1)

theorem Shadows.cost_bound (hs : R.Shadows D T x y) (hh : h ∈ R.rates) (N : ℕ) :
    ∑ t ∈ Finset.range N, ENNReal.ofReal (R.cost h (y t).1 (y t).2) ≤
      (∑ t ∈ Finset.range (N+(L:ℕ)), ENNReal.ofReal (R.cost h (x t).1 (x t).2)) +
      ENNReal.ofReal (((T:ℝ)+(L:ℕ)) * (R.allocationCost h (R.back (y 0).1) (y 0).1.1 +
        R.waitSlope h * ((T:ℝ)+(L:ℕ)))) := by
  refine sum_delay_bound (d := T+(L:ℕ)) ?_ ?_ N
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => R.cost_nonneg hh (hs.constraints j).2.1)]
    apply ENNReal.ofReal_le_ofReal
    let C := R.allocationCost h (R.back (y 0).1) (y 0).1.1 + R.waitSlope h * ((T:ℝ)+(L:ℕ))
    have hb (t : ℕ) (ht : t < T+(L:ℕ)) : R.cost h (y t).1 (y t).2 ≤ C := by
      rw [cost,hs.held t ht]
      exact (R.wait_cost hh hs.box _ (hs.before ht) t).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast ht.le) (R.waitSlope_nonneg hh)) _)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,C] using Finset.sum_le_sum (s := Finset.range (T+(L:ℕ)))
      (fun t ht => hb t (Finset.mem_range.mp ht))
  · intro t
    have ht := Nat.le_add_right (L:ℕ) t
    rw [Nat.add_assoc,cost,cost,hs.receipt ht,hs.copied _ ht]

end OWMR.Retail
