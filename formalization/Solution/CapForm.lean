module

public import Solution.SingleCap

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {a e x : ℝ} {i : Fin R.n} {v : R.Vec}

def allAt (x : ℝ) : R.Vec := fun _ => x
def atOne (e : ℝ) (i : Fin R.n) (x : ℝ) : R.Vec := Function.update (R.allAt e) i x

@[simp] theorem atOne_self (e : ℝ) (i : Fin R.n) (x : ℝ) : R.atOne e i x i = x := by simp [atOne]
@[simp] theorem atOne_other {j : Fin R.n} (hne : j ≠ i) (e x : ℝ) : R.atOne e i x j = e := by
  simp [atOne,Function.update_of_ne hne,allAt]

theorem all_nonneg (he : 0 ≤ e) : 0 ≤ R.allAt e := fun _ => he

theorem one_nonneg (he : 0 ≤ e) (i : Fin R.n) (hx : 0 ≤ x) : 0 ≤ R.atOne e i x := by
  intro j
  rcases eq_or_ne j i with rfl|hj
  · exact (R.atOne_self _ _ _).ge.trans' hx
  · exact (R.atOne_other hj _ _).ge.trans' he

theorem one_mono (e : ℝ) (i : Fin R.n) : Monotone (R.atOne e i) := by
  intro x y h j
  rcases eq_or_ne j i with rfl|hj <;> simp [*]

@[fun_prop] theorem cont_atOne (e : ℝ) (i : Fin R.n) : Continuous (R.atOne e i) := by
  apply continuous_pi
  intro j
  rcases eq_or_ne j i with rfl|hj <;> simp only [atOne,Function.update_self,
    *] <;> fun_prop

def Dormant (a e : ℝ) (ζ : Tail L) : Prop :=
  ∃ w ∈ R.past L, (∃ i, e < R.total - w i) ∧ fromPast a w = ζ

structure CapForm (e : ℝ) (f : R.Vec → ℝ) : Prop where
  sum : ∀ v, 0 ≤ v → f v - f (R.allAt e) =
    ∑ i, (f (R.atOne e i (v i)) - f (R.allAt e))
  flat : ∀ i x, e ≤ x → f (R.atOne e i x) = f (R.allAt e)

structure ByCaps (a e : ℝ) (V : R.State L → ℝ) : Prop where
  form : ∀ ζ ∈ R.generated L a, R.CapForm e (R.continuation a V ζ)
  dormant : ∀ ζ, R.Dormant a e ζ → ∀ i x, 0 ≤ x →
    R.continuation a V ζ (R.atOne e i x) = R.continuation a V ζ (R.allAt e)

variable {R} {f : R.Vec → ℝ}

theorem CapForm.constant (he : 0 ≤ e)
    (h : ∀ v : R.Vec, 0 ≤ v → f v = f (R.allAt e)) : R.CapForm e f := by
  refine ⟨fun v hv => ?_,fun i x hx => h _ (R.one_nonneg he i (he.trans hx))⟩
  rw [h _ hv,sub_self]
  exact (Finset.sum_eq_zero (fun i _ => sub_eq_zero.mpr (h _ (R.one_nonneg he i (hv i))))).symm

theorem CapForm.single (he : 0 ≤ e) (i : Fin R.n)
    (h : ∀ v w : R.Vec, 0 ≤ v → 0 ≤ w → v i = w i → f v = f w)
    (hf : ∀ j x, e ≤ x → f (R.atOne e j x) = f (R.allAt e)) : R.CapForm e f := by
  refine ⟨fun v hv => ?_,hf⟩
  rw [Finset.sum_eq_single i]
  · rw [h v (R.atOne e i (v i)) hv (R.one_nonneg he i (hv i)) (R.atOne_self _ _ _).symm]
  · intro j _ hj
    exact sub_eq_zero.mpr (h _ _ (R.one_nonneg he j (hv j)) (R.all_nonneg he)
      (R.atOne_other hj.symm _ _))
  · simp

theorem CapForm.scale (H : R.CapForm e f) (β : ℝ) :
    R.CapForm e (fun v => β * f v) := by
  refine ⟨fun v hv => ?_,fun _ _ hx => congrArg (β * ·) (H.flat _ _ hx)⟩
  rw [← mul_sub,H.sum _ hv,Finset.mul_sum]
  simp only [mul_sub]

theorem CapForm.under {g : R.Vec → ℝ} (H : R.CapForm e f) (he : 0 ≤ e)
    (h : ∃ m, ∀ v, 0 ≤ v → g v = f v + m) : R.CapForm e g := by
  obtain ⟨m,hm⟩ := h
  refine ⟨fun v hv => ?_,fun i x hx => ?_⟩
  · rw [hm v hv,hm _ (R.all_nonneg he),add_sub_add_right_eq_sub,H.sum _ hv]
    exact Finset.sum_congr rfl (fun j _ => by rw [hm _ (R.one_nonneg he j (hv j)),
      add_sub_add_right_eq_sub])
  · rw [hm _ (R.one_nonneg he i (he.trans hx)),hm _ (R.all_nonneg he),H.flat _ _ hx]

end OWMR.Retail
