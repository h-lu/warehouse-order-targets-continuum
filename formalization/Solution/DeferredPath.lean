module

public import Solution.DeferredCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

variable (R)
def defers (κ γ : ℝ) (S : Finset ℕ) (u : R.Joint L) (j : ℕ) :=
  if j ∈ S then γ * R.discrepancy κ u j else 0

def deferred (κ γ : ℝ) (S : Finset ℕ) (u : R.Joint L) : R.Process L :=
  fun j => (R.restore (R.midPair u) (R.defers κ γ S u) j,(u j).2)

@[fun_prop] theorem meas_defers (κ γ : ℝ) (S : Finset ℕ) (j : ℕ) :
    Measurable (fun u : R.Joint L => R.defers κ γ S u j) := by
  unfold defers
  by_cases h : j ∈ S <;> simp only [h,↓reduceIte] <;> fun_prop

@[fun_prop] theorem meas_arriving (κ γ : ℝ) (S : Finset ℕ) (j : ℕ) :
    Measurable (fun u : R.Joint L => arriving L (R.defers κ γ S u) j) := by
  unfold arriving
  by_cases h : (L:ℕ) ≤ j <;> simp only [h,↓reduceIte] <;> fun_prop

@[fun_prop] theorem meas_midPair (j : ℕ) :
    Measurable (fun u : R.Joint L => R.midPair u j) := by
  unfold midPair
  have hm : Measurable (fun u : R.Joint L => u j) := measurable_pi_apply j
  exact (measurable_const (a := (1/2 : ℝ))).smul (hm.fst.fst.add hm.fst.snd)

@[fun_prop] theorem meas_cuts (κ γ : ℝ) (S : Finset ℕ) (j : ℕ) :
    Measurable (fun u : R.Joint L => R.cuts (R.midPair u) (R.defers κ γ S u) j) := by
  have hm : Continuous (fun q : R.Pair L × ℝ =>
      takeUp (q.1.1.1 - q.1.2.1) (max (q.2 - R.residual q.1) 0)) :=
    cont_takeUp.comp (show Continuous (fun q : R.Pair L × ℝ =>
      (q.1.1.1 - q.1.2.1, max (q.2 - R.residual q.1) 0)) by unfold residual; fun_prop)
  exact hm.measurable.comp ((R.meas_midPair (L := L) j).prodMk (R.meas_arriving κ γ S j))

theorem meas_deferred (κ γ : ℝ) (S : Finset ℕ) : Measurable (R.deferred (L := L) κ γ S) := by
  apply Measurable.of_eval
  intro j
  have hm := R.meas_midPair (L := L) j
  have hp : Measurable (fun u : R.Joint L => previous (R.cuts (R.midPair u) (R.defers κ γ S u)) j) := by
    cases j with
    | zero => simp
    | succ n => simp only [previous_succ]; exact R.meas_cuts _ _ _ _
  refine Measurable.prodMk (Measurable.prodMk (Measurable.prodMk (hm.fst.fst.add hp) ?_)
    ((hm.snd.fst.add (R.meas_cuts _ _ _ _)).prodMk (hm.snd.snd.add (R.meas_defers _ _ _ _))))
    (measurable_pi_apply j).snd
  exact Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp hm.fst.snd).add (R.meas_arriving _ _ _ _)

theorem past_deferred (κ γ : ℝ) (S : Finset ℕ) : R.PastMap (R.deferred (L := L) κ γ S) := by
  intro t u v he
  have hx (j) (hj : j ≤ t) : (u j).1 = (v j).1 := by
    rcases hj.eq_or_lt with rfl|hl
    · exact congrArg Prod.snd he
    exact congrArg Prod.fst (congrFun (congrArg Prod.fst he) ⟨j,hl⟩)
  have h₁ (j) (hj : j ≤ t) : R.midPair u j = R.midPair v j := by simp only [midPair,hx j hj]
  have h₂ (j) (hj : j ≤ t) : R.defers κ γ S u j = R.defers κ γ S v j := by
    simp only [defers,discrepancy,hx j hj]
  have h₃ (j) (hj : j ≤ t+(L:ℕ)) :
      arriving L (R.defers κ γ S u) j = arriving L (R.defers κ γ S v) j := by
    unfold arriving
    rw [h₂ _ (by omega)]
  have h₄ (j) (hj : j ≤ t) :
      R.cuts (R.midPair u) (R.defers κ γ S u) j = R.cuts (R.midPair v) (R.defers κ γ S v) j := by
    rw [cuts,cuts,h₁ j hj,h₃ _ (by omega)]
  simp only [deferred,restore,altered,previous,h₁ t le_rfl,h₂ t le_rfl,h₄ t le_rfl,
    h₄ (t-1) (Nat.sub_le _ _)]
  have hv (i : Fin L) := h₃ (t+i.val) (by omega)
  simp only [hv]

end OWMR.Retail
