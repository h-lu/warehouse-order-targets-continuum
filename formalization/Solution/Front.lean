module

public import Solution.Clip

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {B : Type} [MeasurableSpace B]
  {u : ℕ → R.Pair L} {D : ℕ → R.Vec}

theorem coord_shift (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    (t n : ℕ) (j : Fin L) (hn : j.val + n ≤ (L:ℕ)) :
    (u (t+n)).1.2 j =
      (if hj : j.val + n < (L:ℕ) then (u t).1.2 ⟨j.val + n,hj⟩ else (u t).2.2) +
        ∑ k ∈ Finset.range n, ∑ i, D (t+k) i := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, hs, Finset.sum_range_succ]
    simp only [nextState]
    by_cases hj : j.val + 1 < (L:ℕ)
    · rw [dite_eq_left hj, ih ⟨j.val+1,hj⟩ (by simp; omega), add_assoc]
      simp only [show j.val + 1 + n = j.val + (n+1) by omega]
    · have hn0 : n = 0 := by omega
      subst n
      simp [hj]

theorem front_shift (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    (t : ℕ) :
    R.front (u (t+(L:ℕ))).1 = (u t).2.2 + R.X L (fun j => D (t+j.val)) := by
  rw [front,R.coord_shift hs _ _ _ (by simp),dite_eq_right (by simp),X,
    Fin.sum_univ_eq_sum_range (fun k => ∑ i, D (t+k) i)]

theorem front_initial (hs : ∀ t, (u (t+1)).1 = R.nextState (u t).1 (u t).2 (D t))
    {n : ℕ} (hn : n < (L:ℕ)) :
    R.front (u n).1 = (u 0).1.2 ⟨n,hn⟩ + ∑ k ∈ Finset.range n, ∑ i, D k i := by
  simpa [hn,front] using R.coord_shift hs 0 n ⟨0,L.pos⟩ (by simpa using hn.le)

theorem fresh_future {Q : Measure (R.Tape B)} (hq : R.Fresh Q) (t : ℕ) :
    MeasurePreserving (fun u => (R.seen t u,fun k : ℕ => (u (t+k)).2)) Q
      ((Q.map (R.seen t)).prod R.stream) := ⟨by fun_prop,hq.2 t⟩

theorem fresh_window {Q : Measure (R.Tape B)} (hq : R.Fresh Q) (m t : ℕ) :
    MeasurePreserving (fun u => (R.seen t u,R.window m t u)) Q
      ((Q.map (R.seen t)).prod (R.words m)) := by
  have := hq.1
  exact ((MeasurePreserving.id _).prod
    (show MeasurePreserving (fun D : ℕ → R.Vec => fun j : Fin m => D j.val)
      R.stream (R.words m) from ⟨by fun_prop,R.stream_words Fin.val_injective⟩)).comp
        (R.fresh_future hq t)

theorem fresh_day {Q : Measure (R.Tape B)} (hq : R.Fresh Q) (t : ℕ) :
    MeasurePreserving (fun u => (R.seen t u,(u t).2)) Q
      ((Q.map (R.seen t)).prod R.day) := by
  have := hq.1
  exact ((MeasurePreserving.id _).prod (R.stream_eval 0)).comp (R.fresh_future hq t)

end OWMR.Retail
