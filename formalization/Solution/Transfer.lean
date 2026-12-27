module

public import Solution.SplitFamily

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e b : ℝ} {V : R.State L → ℝ} {ζ : Tail L}
  {v w : R.Vec} {i j : Fin R.n} {δ : ℝ}

theorem strict_transfer {x y : ℝ} {f : ℝ → ℝ} {X : Set ℝ}
    (hf : StrictConvexOn ℝ X f) (hx : x ∈ X) (hy : y ∈ X)
    (hd : 0 < δ) (hl : δ < y-x) : f (x+δ) + f (y-δ) < f x + f y := by
  have hp := hd.trans hl
  let t := δ / (y-x)
  have ht : 0 < t := div_pos hd hp
  have hu : 0 < 1-t := sub_pos.mpr ((div_lt_one hp).mpr hl)
  have ht' : t*(y-x) = δ := div_mul_cancel₀ _ hp.ne'
  have hne : x ≠ y := (sub_pos.mp hp).ne
  have h₁ := hf.2 hx hy hne hu ht (sub_add_cancel _ _)
  have h₂ := hf.2 hy hx hne.symm hu ht (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (1-t)*x + t*y = x+δ by linarith] at h₁
  rw [show (1-t)*y + t*x = y-δ by linarith] at h₂
  linarith

def transfer (R : Retail) (v : R.Vec) (i j : Fin R.n) (δ : ℝ) : R.Vec :=
  Function.update (Function.update v i (v i-δ)) j (v j+δ)

theorem transfer_le (hn : i ≠ j) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hi : δ ≤ v i) :
    0 ≤ R.transfer v i j δ ∧ ∑ k, R.transfer v i j δ k = ∑ k, v k := by
  refine ⟨R.update_nonneg (R.update_nonneg hv i (sub_nonneg.mpr hi)) j (add_nonneg (hv j) hd),?_⟩
  rw [transfer,R.total_update,R.total_update,Function.update_of_ne hn.symm]
  ring

theorem transfer_cap (hn : i ≠ j) (hv : v ≤ w) (hd : 0 ≤ δ) (hj : v j + δ ≤ w j) :
    R.transfer v i j δ ≤ w := by
  intro k
  unfold transfer
  rcases eq_or_ne k j with rfl|hk
  · rw [Function.update_self]; exact hj
  rw [Function.update_of_ne hk]
  rcases eq_or_ne k i with rfl|hk'
  · rw [Function.update_self]; exact (sub_le_self _ hd).trans (hv _)
  rw [Function.update_of_ne hk']; exact hv _

theorem Detailed.transfer_cost (S : R.Detailed a e V) (h : ℝ) (hζ : ζ ∈ R.generated L a)
    (hn : i ≠ j) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hi : δ ≤ v i) :
    R.fixedJ h a V ζ (R.transfer v i j δ) - R.fixedJ h a V ζ v =
      R.piece h a e V ζ i (v i-δ) - R.piece h a e V ζ i (v i) +
      (R.piece h a e V ζ j (v j+δ) - R.piece h a e V ζ j (v j)) := by
  have h₁ := S.update h hζ hv i (sub_nonneg.mpr hi)
  have h₂ := S.update h hζ (R.update_nonneg hv i (sub_nonneg.mpr hi)) j (add_nonneg (hv j) hd)
  rw [Function.update_of_ne hn.symm] at h₂
  unfold transfer
  linarith

theorem OpenSplit.exchange (P : R.OpenSplit h a V ζ b v)
    (S : R.Detailed a e V) (hζ : ζ ∈ R.generated L a) (hn : i ≠ j)
    (hd : 0 ≤ δ) (hi : δ ≤ v i) :
    R.piece h a e V ζ i (v i) + R.piece h a e V ζ j (v j) ≤
      R.piece h a e V ζ i (v i-δ) + R.piece h a e V ζ j (v j+δ) := by
  obtain ⟨hx,ht⟩ := transfer_le hn P.nonneg hd hi
  have h' := P.least _ hx (P.total.trans_eq ht.symm)
  linarith [S.transfer_cost h hζ hn P.nonneg hd hi]

end OWMR.Retail
