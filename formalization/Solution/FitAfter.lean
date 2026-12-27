module

public import Solution.FitPath

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped Classical
variable (R : Retail) {L : ℕ+} {z : Seed} {h a : ℝ} {u : ℕ → R.Pair L} {D : ℕ → R.Vec}

theorem X_coord {l : ℕ} {w : Fin l → R.Vec} (hw : w ∈ R.wordBox l) (j : Fin l) (i : Fin R.n) :
    R.X l w ≤ l * R.total - R.A i + w j i := by
  have hle : R.A i - w j i ≤ R.total - ∑ k, w j k := by
    simpa only [Pi.sub_apply,Finset.sum_sub_distrib,total] using
      R.coord_le_sum (sub_nonneg.mpr (hw j).2) i
  have ht := Finset.single_le_sum (f := fun k => R.total - ∑ r, w k r)
    (fun k _ => sub_nonneg.mpr (R.sum_le_total (hw k))) (Finset.mem_univ j)
  rw [← T,R.T_eq] at ht
  linarith

theorem fit_last (ha : a ≤ R.edge L) (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    (hD : ∀ t, D t ∈ R.box) {k : ℕ} (hk : (u k).2.2 = a) (i : Fin R.n) :
    R.front (u (k+(L:ℕ))).1 ≤ a + ((L:ℕ):ℝ) * R.total - R.A i + D (k+(L:ℕ)-1) i ∧
    R.front (u (k+(L:ℕ))).1 ≤ D (k+(L:ℕ)-1) i := by
  let j : Fin L := ⟨(L:ℕ)-1,Nat.sub_lt L.pos Nat.one_pos⟩
  have hx := R.X_coord (w := fun r : Fin L => D (k+r.val)) (fun r => hD _) j i
  rw [show k + j.val = k+(L:ℕ)-1 by dsimp [j]; have := L.pos; omega] at hx
  rw [R.front_shift hs k,hk]
  unfold edge at ha
  constructor <;> linarith [R.d_le i]

theorem split_fits (hh : h ∈ R.rates) {b : ℝ} {v r : R.Vec} (hv : R.Split h b v)
    (hr : 0 ≤ r) (hb : ∀ i, b ≤ r i) : v ≤ r := by
  intro i
  have hi := R.coord_le_sum hv.1 i
  rw [R.split_sum hh hv] at hi
  exact hi.trans (max_le (hb i) (hr i))

variable {R}

theorem FitPath.before (hf : R.FitPath a h D u) {τ : ℕ}
    (he : ∀ t, τ ≤ t ↔ 0 ≤ (u t).1.1 ∧ (u t).2.2 = a) {t : ℕ} (ht : t < τ+(L:ℕ)) :
    (u t).2.1 = (u t).1.1 := by
  rw [hf.action,ite_eq_right]
  rintro ⟨⟨k,hk,hr⟩,_⟩
  have := (he k).mpr hr
  omega

theorem FitPath.after (hf : R.FitPath a h D u) (hh : h ∈ R.rates) (ha : a ≤ R.edge L) {τ : ℕ}
    (he : ∀ t, τ ≤ t ↔ 0 ≤ (u t).1.1 ∧ (u t).2.2 = a) {t : ℕ} (ht : τ+(L:ℕ) ≤ t) :
    let b := R.front (u t).1
    (∀ i, b ≤ a + ((L:ℕ):ℝ) * R.total - R.A i + D (t-1) i ∧
      b ≤ D (t-1) i ∧ D (t-1) i ≤ (u t).1.1 i) ∧
    (∀ v, R.Split h b v → v ≤ (u t).1.1) ∧ R.Split h b (u t).2.1 := by
  have hl := L.pos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (L:ℕ) ≤ t by omega)
  rw [add_comm (L:ℕ) k] at ht ⊢
  have hk := (he k).mp (by omega)
  have hd (i : Fin R.n) : D (k+(L:ℕ)-1) i ≤ (u (k+(L:ℕ))).1.1 i := by
    have h := ((hf.local_step hh (k+(L:ℕ)-1) i).2
      (((he _).mp (show τ ≤ k+(L:ℕ)-1 by omega)).1 i)).2
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hu := R.fit_last ha hf.step hf.box hk.2
  have hfit (v : R.Vec) (hv : R.Split h (R.front (u (k+(L:ℕ))).1) v) : v ≤ (u (k+(L:ℕ))).1.1 :=
    R.split_fits hh hv ((he _).mp (by omega)).1 (fun i => (hu i).2.trans (hd i))
  refine ⟨fun i => ⟨(hu i).1,(hu i).2,hd i⟩,hfit,?_⟩
  have hg := R.greedy_split hh (R.front (u (k+(L:ℕ))).1)
  rw [hf.action,ite_eq_left (show R.dispatchNow a h u (k+(L:ℕ)) from ⟨⟨k,rfl,hk⟩,hfit _ hg⟩)]
  exact hg

end OWMR.Retail
