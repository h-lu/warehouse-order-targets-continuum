module

public import Solution.Mesh

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem alternating_sum (a b : ℕ → ℝ) (n : ℕ)
    (he : ∀ j, j+1 ≤ n → 2*a (j+1) ≤ b j + b (j+1)) :
    2 * (∑ j ∈ Finset.range (n+1), ((a j+a (j+1))/2 - b j)) ≤
      (a 0 - b 0) + (a (n+1) - b n) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (fun j hj => he j (by omega)),he n (by omega)]

theorem in_mid {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (x+y)/2 ∈ Icc a b := ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}


theorem Varying.gap_sum (A : R.Varying W) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} {K : ℝ}
    (hc : ∀ x ∈ Icc W.α W.β, ∀ y ∈ Icc W.α W.β, f ((x+y)/2) ≤ (f x + f y)/2)
    (hl : ∀ x ∈ Icc W.α W.β, ∀ y ∈ Icc W.α W.β, |f x - f y| ≤ K * |x-y|) :
    (∑ j ∈ Finset.range n, midGap f (W.mesh n j) (W.mesh n (j+1))) ≤ K * W.width n / 2 := by
  obtain _|m := n
  · omega
  let n := m+1
  let z := W.mesh n
  let u (j) := (z j+z (j+1))/2
  have hu (j) (hj : j < n) : u j ∈ Icc W.α W.β :=
    in_mid (A.mesh_mem hn hj.le) (A.mesh_mem hn hj)
  have hz (j) : z (j+1) = z j + W.width n := W.mesh_succ _ _
  have he (j) (hj : j+1 ≤ m) : 2*f (z (j+1)) ≤ f (u j) + f (u (j+1)) := by
    have hr := hc _ (hu j (by unfold n; omega)) _ (hu (j+1) (by unfold n; omega))
    rw [show (u j+u (j+1))/2 = z (j+1) by unfold u; rw [hz (j+1),hz]; ring] at hr
    linarith
  have ht : 0 < W.width n := A.mesh_pos hn
  have ha := hl _ (A.mesh_mem hn (Nat.zero_le _)) _ (hu 0 hn)
  have hb := hl _ (A.mesh_mem hn le_rfl) _ (hu m (by unfold n; omega))
  change |f (z 0) - f (u 0)| ≤ K * |z 0 - u 0| at ha
  change |f (z (m+1)) - f (u m)| ≤ K * |z (m+1) - u m| at hb
  rw [show z 0 - u 0 = -(W.width n/2) by unfold u; rw [hz]; ring,
    abs_neg,abs_of_pos (half_pos ht)] at ha
  rw [show z (m+1) - u m = W.width n/2 by unfold u; rw [hz]; ring,
    abs_of_pos (half_pos ht)] at hb
  change (∑ j ∈ Finset.range (m+1), ((f (z j)+f (z (j+1)))/2 - f (u j))) ≤ K * W.width n / 2
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2,
    alternating_sum (fun j => f (z j)) (fun j => f (u j)) m he]

end OWMR.Retail
