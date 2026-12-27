module

public import Solution.FitRule

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped Classical

variable (R : Retail) {L : ℕ+} {z : Seed} {h a : ℝ}
  {u : ℕ → R.Pair L} {D : ℕ → R.Vec}

def dispatchNow (a h : ℝ) (u : ℕ → R.Pair L) (t : ℕ) : Prop :=
  (∃ i, i + (L:ℕ) = t ∧ 0 ≤ (u i).1.1 ∧ (u i).2.2 = a) ∧
    R.greedy h (R.front (u t).1) ≤ (u t).1.1

structure FitPath (a h : ℝ) (D : ℕ → R.Vec) (u : ℕ → R.Pair L) : Prop where
  box : ∀ t, D t ∈ R.box
  step : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t)
  purchase : ∀ t, (u t).2.2 = min (R.back (u t).1) a
  action : ∀ t, (u t).2.1 = if R.dispatchNow a h u t then
    R.greedy h (R.front (u t).1) else (u t).1.1

theorem fit_path (h a : ℝ) (ξ : R.Stock L) (ω : z.Ω × (ℕ → R.Vec))
    (hD : ∀ t, ω.2 t ∈ R.box) :
    R.FitPath a h ω.2 (R.transformed h ξ (R.fitRule h a) ω) := by
  refine ⟨hD,R.transformed_step _ _ _ _,R.fit_p h a ξ ω,?_⟩
  intro t
  let π : R.Policy L z := R.fitRule h a
  let H := history R.step ξ π ω t
  let x := R.transformed h ξ π ω
  have he (i : Fin t) : R.ready a (R.project h (H.2 i).1) ↔
      0 ≤ (x i.val).1.1 ∧ (x i.val).2.2 = a := by
    unfold H
    rw [R.history_past,ready]
    have hp : (x i.val).2.2 = min (R.back (x i.val).1) a := R.fit_p h a ξ ω _
    rw [hp,min_eq_right_iff]
    rfl
  have hsend : R.send h a H ↔ R.dispatchNow a h x t := by
    apply and_congr_left'
    constructor
    · rintro ⟨i,hi,hr⟩
      exact ⟨i.val,hi,(he i).mp hr⟩
    · rintro ⟨i,hi,hr⟩
      exact ⟨⟨i,by have := L.pos; omega⟩,hi,(he _).mpr hr⟩
  rw [R.fit_encoding]
  change (if R.send h a H then R.greedy h (R.front (x t).1) else (x t).1.1) = _
  simp only [hsend]
  rfl

variable {R}

theorem FitPath.local_step (hf : R.FitPath a h D u) (hh : h ∈ R.rates) (t : ℕ)
    (i : Fin R.n) :
    ((u t).1.1 i < 0 → (u (t+1)).1.1 i = (u t).1.1 i + D t i) ∧
    (0 ≤ (u t).1.1 i → 0 ≤ (u t).2.1 i ∧ D t i ≤ (u (t+1)).1.1 i) := by
  rw [hf.step]
  simp only [nextState,Pi.add_apply,hf.action]
  split_ifs with hs
  · have hi : 0 ≤ R.greedy h (R.front (u t).1) i := R.greedy_nonneg hh _ i
    exact ⟨fun hn => False.elim (hn.not_ge (hi.trans (hs.2 i))),
      fun _ => ⟨hi,le_add_of_nonneg_left hi⟩⟩
  · exact ⟨fun _ => rfl, fun hi => ⟨hi,le_add_of_nonneg_left hi⟩⟩

theorem FitPath.remains (hf : R.FitPath a h D u) (hh : h ∈ R.rates)
    {t j : ℕ} (htj : t ≤ j) (ht : 0 ≤ (u t).1.1) : 0 ≤ (u j).1.1 := by
  induction j, htj using Nat.le_induction with
  | base => exact ht
  | succ j _ ih =>
    exact fun i => ((hf.box j).1 i).trans (((hf.local_step hh j i).2 (ih i)).2)

theorem FitPath.entry (hf : R.FitPath a h D u) (hh : h ∈ R.rates) {t : ℕ}
    (ht : ∀ i, max (a - R.back (u 0).1) (∑ i, |(u 0).1.1 i|) ≤ R.cumulative D t i) :
    0 ≤ (u t).1.1 ∧ (u t).2.2 = a := by
  refine ⟨?_,R.base_reached hf.step hf.purchase hf.box t (fun i => (le_max_left _ _).trans (ht i))⟩
  exact fun i => R.reach_nonneg (D := D) (r := fun t => (u t).1.1)
    (fun j k => ⟨(hf.local_step hh j k).1,fun hn =>
      ((hf.box j).1 k).trans (((hf.local_step hh j k).2 hn).2)⟩) t i
    ((R.neg_le_abs_sum (u 0).1.1 i).trans ((le_max_right _ _).trans (ht i)))

variable (R)

theorem fit_entry (hh : h ∈ R.rates) (a : ℝ) (ξ : R.Stock L) (z : Seed) :
    ∃ τ, R.EntryDate z τ ∧ ∀ᵐ ω ∂R.experiment z, ∀ t, τ ω ≤ t ↔
      0 ≤ (R.transformed h ξ (R.fitRule h a) ω t).1.1 ∧
        (R.transformed h ξ (R.fitRule h a) ω t).2.2 = a := by
  let π : R.Policy L z := R.fitRule h a
  let x := R.transformed h ξ π
  let P := fun t => {ω | 0 ≤ (x ω t).1.1 ∧ (x ω t).2.2 = a}
  let c := max (a - R.back (R.project h ξ)) (∑ i, |(R.project h ξ).1 i|)
  refine R.entry_date P ?_ ?_ c 0 ?_
  · intro t
    have hm := R.transformed_adapted h ξ π t
    exact (measurableSet_le measurable_const hm.fst.fst).inter
      (measurableSet_eq_fun hm.snd.snd measurable_const)
  · filter_upwards [R.experiment_ae z] with ω hω
    have hf := R.fit_path h a ξ ω hω
    exact fun t j htj ht => ⟨hf.remains hh htj ht.1,
      R.base_remains hf.step hf.purchase hω ht.2 htj⟩
  · filter_upwards [R.experiment_ae z] with ω hω
    exact fun t ht => (R.fit_path h a ξ ω hω).entry hh ht.2

end OWMR.Retail
