module

public import Solution.ReceiptAverage

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

def trivialSeed : Seed where
  Ω := Unit
  law := Measure.dirac ()

variable (R : Retail) {L : ℕ+} {z : Seed} {a : ℝ} {D : ℕ → R.Vec} {u : ℕ → R.Pair L}

theorem sum_nonneg {d : R.Vec} (hd : 0 ≤ d) : 0 ≤ ∑ i, d i :=
  Finset.sum_nonneg fun i _ => hd i

theorem sum_le_total {d : R.Vec} (hd : d ∈ R.box) : ∑ i, d i ≤ R.total :=
  Finset.sum_le_sum fun i _ => hd.2 i

theorem coord_le_sum {d : R.Vec} (hd : 0 ≤ d) (i : Fin R.n) : d i ≤ ∑ j, d j :=
  Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)

theorem base_p (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    (hp : ∀ t, (u t).2.2 = min (R.back (u t).1) a) (hD : ∀ t, D t ∈ R.box) (t : ℕ) :
    (u t).2.2 = min (R.back (u 0).1 + ∑ i, R.cumulative D t i) a := by
  induction t with
  | zero => simpa using hp 0
  | succ t ih =>
    rw [hp,hs,R.next_back,ih,R.cum_step]
    simp only [Pi.add_apply,Finset.sum_add_distrib,← add_assoc,← min_add_add_right]
    rw [min_assoc,min_eq_right (le_add_of_nonneg_right (R.sum_nonneg (hD t).1))]

theorem base_reached (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    (hp : ∀ t, (u t).2.2 = min (R.back (u t).1) a) (hD : ∀ t, D t ∈ R.box) (t : ℕ)
    (ht : ∀ i, a - R.back (u 0).1 ≤ R.cumulative D t i) : (u t).2.2 = a := by
  rw [R.base_p hs hp hD t]
  apply min_eq_right
  rw [add_comm,← sub_le_iff_le_add]
  let i : Fin R.n := ⟨0, by have := R.two; omega⟩
  exact (ht i).trans (R.coord_le_sum (R.cum_nonneg hD t) i)

theorem base_remains (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    (hp : ∀ t, (u t).2.2 = min (R.back (u t).1) a) (hD : ∀ t, D t ∈ R.box)
    {t j : ℕ} (ht : (u t).2.2 = a) (hj : t ≤ j) : (u j).2.2 = a := by
  induction j, hj using Nat.le_induction with
  | base => exact ht
  | succ j _ ih =>
    rw [hp,hs,R.next_back,ih,min_eq_right (le_add_of_nonneg_right (R.sum_nonneg (hD j).1))]

def base_interval (s : R.State L) (a : ℝ) : Set ℝ :=
  Icc (min (R.back s) a) (max (R.front s) a + (L:ℕ) * R.total)

theorem front_base_mem (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    (hp : ∀ t, (u t).2.2 = min (R.back (u t).1) a) (hD : ∀ t, D t ∈ R.box)
    (h0 : R.PhysicalState (u 0).1) (t : ℕ) :
    R.front (u t).1 ∈ R.base_interval (u 0).1 a := by
  rcases lt_or_ge t (L:ℕ) with ht|ht
  · rw [R.front_initial hs ht]
    refine ⟨((min_le_left _ _).trans (R.back_le_at h0 _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => R.sum_nonneg (hD k).1)),?_⟩
    refine add_le_add ((R.front_le_at h0 _).trans (le_max_left _ _)) ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range t, R.total := Finset.sum_le_sum fun k _ => R.sum_le_total (hD k)
      _ = t * R.total := by simp
      _ ≤ (L:ℕ) * R.total := by gcongr; exact R.total_pos.le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm (L:ℕ) j,R.front_shift hs]
  have hx := R.X_mem (L:ℕ) (w := fun i => D (j+i.val)) (fun i => hD _)
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_right hx.1)
    rw [R.base_p hs hp hD j]
    exact min_le_min_right _ (le_add_of_nonneg_right (R.sum_nonneg (R.cum_nonneg hD j)))
  exact add_le_add ((hp j).le.trans ((min_le_right _ _).trans (le_max_right _ _))) hx.2

end OWMR.Retail
