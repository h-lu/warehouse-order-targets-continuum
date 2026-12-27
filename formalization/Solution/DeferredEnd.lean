module

public import Solution.DeferralLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

theorem arriving_defers (R : Retail) (κ γ : ℝ) (S : Finset ℕ) (u : R.Joint L)
    (hj : ∀ t ∈ S, t+(L:ℕ) ≠ j) : arriving L (R.defers κ γ S u) j = 0 := by
  unfold arriving defers
  split
  · exact ite_eq_right (fun h => hj _ h (by omega))
  · rfl

theorem JointRun.restored (H : R.JointRun u) {S : Finset ℕ} (κ γ : ℝ)
    (hj : ∀ t ∈ S, t+(L:ℕ)+2 ≤ j) : (R.deferred κ γ S u j).1 = R.midPair u j := by
  have hz (i : Fin L) := R.arriving_defers κ γ S u (j := j+i.val)
    (fun t ht => by have := hj _ ht; omega)
  have h₀ := H.mid.cuts_none (R.arriving_defers κ γ S u (j := j)
    (fun t ht => by have := hj _ ht; omega))
  have h₁ := H.mid.cuts_none (R.arriving_defers κ γ S u (j := j-1)
    (fun t ht => by have := hj _ ht; omega))
  have he : R.defers κ γ S u j = 0 := ite_eq_right (fun ht => by have := hj _ ht; omega)
  simp only [deferred,restore,altered,previous,h₀,h₁,he,hz,add_zero,ite_self]

theorem defers_single (R : Retail) (κ γ : ℝ) (u : R.Joint L) (t j : ℕ) :
    R.defers κ γ {t} u j = if j = t then γ*R.discrepancy κ u t else 0 := by
  by_cases hj : j = t <;> simp [defers,hj]

theorem previous_single (R : Retail) (κ γ : ℝ) (u : R.Joint L) (t j : ℕ) :
    previous (R.defers κ γ {t} u) j = if j = t+1 then γ*R.discrepancy κ u t else 0 := by
  cases j with
  | zero => simp
  | succ j => simp only [previous_succ,R.defers_single,Nat.succ.injEq]

theorem arrival_single (R : Retail) (κ γ : ℝ) (u : R.Joint L) (t : ℕ) :
    arriving L (R.defers κ γ {t} u) (t+(L:ℕ)) = γ*R.discrepancy κ u t := by
  rw [arriving_receipt,R.defers_single,ite_eq_left rfl]

theorem except_single (R : Retail) (κ γ : ℝ) (u : R.Joint L) (hj : j ≠ t+(L:ℕ)) :
    arriving L (R.defers κ γ {t} u) j = 0 :=
  R.arriving_defers κ γ _ u (by simpa using hj.symm)

theorem repay_single (R : Retail) (κ γ : ℝ) (u : R.Joint L) (t : ℕ) (H : R.JointRun u) :
    let k := t+(L:ℕ)
    let d := R.cuts (R.midPair u) (R.defers κ γ {t} u) k
    let x := (R.deferred κ γ {t} u (k+1)).1
    let y := R.midPair u (k+1)
    (R.decode x.1 x.2).2 = (R.decode y.1 y.2).2 + d := by
  dsimp only
  have he := H.mid.cuts_none (R.except_single κ γ u (t := t)
    (j := t+(L:ℕ)+1) (by omega))
  simp only [deferred,decode,restore,altered,previous_succ,he,add_zero,add_sub_right_comm]

end OWMR.Retail
