module

public import Solution.CompactBox

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {x : ℕ → R.Pair L} {D : ℕ → R.Vec}
    {P B h c : ℝ} {M S K : ℝ → ℝ} {V : R.State L → ℝ} {Q : Measure (R.Process L)}

theorem stream_grows : ∀ᵐ D ∂R.stream, ∀ n : ℕ, ∃ t, ∀ i, (n:ℝ) ≤ R.cumulative D t i := by
  apply ae_all_iff.mpr
  intro n
  obtain ⟨_,hn⟩ := (Measure.ae_ae_of_ae_prod
    (R.filled_eventually trivialSeed n 0)).exists
  exact hn.mono fun _ ⟨t,ht⟩ => ⟨t,ht.2⟩

theorem fresh_grows (hQ : R.Lawful Q) :
    ∀ᵐ u ∂Q, ∀ n : ℕ, ∃ t, ∀ i, (n:ℝ) ≤ R.cumulative (fun j => (u j).2) t i := by
  have := hQ.1.1
  have hm := measurePreserving_snd.comp (R.fresh_future hQ.1 0)
  simpa only [Function.comp_apply,zero_add] using hm.quasiMeasurePreserving.ae R.stream_grows

theorem Controlled.last_grows {R : Retail} {x : ℕ → R.Pair L} {D : ℕ → R.Vec}
    (H : R.Controlled P M D x) (i : Fin R.n) (t : ℕ) :
    min (R.back (x 0).1 + R.cumulative D t i) (-R.LA L) ≤ R.back (x t).1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [H.step,R.next_back,R.cum_step,Pi.add_apply,← add_assoc]
    have hp := (H.bounds t).1
    rw [floorP,neg_mul] at hp
    have ha := (le_min ih (min_le_right _ (-R.LA L))).trans hp
    refine le_trans ?_ (add_le_add ha (R.coord_le_sum (H.demand t).1 i))
    rw [← min_add_add_right]
    exact min_le_min le_rfl (le_add_of_nonneg_right ((H.demand t).1 i))

theorem Controlled.enters {R : Retail} {x : ℕ → R.Pair L} {D : ℕ → R.Vec}
    (H : R.Controlled P M D x) (hP : 0 < P) (hB : R.LargeBox L P M B)
    (hd : ∀ n : ℕ, ∃ t, ∀ i, (n:ℝ) ≤ R.cumulative D t i) :
    ∀ᶠ t in atTop, (x t).1 ∈ R.compactStates L P B := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-R.LA L - R.back (x 0).1)
  obtain ⟨u,hu⟩ := hd n
  have hb (t : ℕ) (ht : u ≤ t) : -R.LA L ≤ R.back (x t).1 := by
    let i := R.lowStore
    exact (le_min (by linarith [(hu i).trans (R.cum_mono H.demand ht i)]) le_rfl).trans
      (H.last_grows i t)
  have hc (t : ℕ) (ht : (L:ℕ) ≤ t) :=
    R.profile_later (T := P + R.LA L) H.demand H.step
      (fun j => by simpa using (H.bounds j).2.1) ht
  filter_upwards [eventually_ge_atTop (u+(L:ℕ)+1)] with t ht
  cases t with
  | zero => omega
  | succ t =>
    refine ⟨H.state _,hb _ (by omega),R.profile_iff.mp (hc _ (by omega)),fun i => ?_⟩
    have h := (H.bounds t).2.2 _ (R.pipe_norm hP (H.state t)
      (hb t (by omega)) (hc t (by omega)))
    rw [H.step]
    exact (add_le_add ((R.coord_le_sum (H.action t).2 i).trans h)
      ((R.coord_le_sum (H.demand t).1 i).trans (R.sum_le_total (H.demand t)))).trans hB.split.le

theorem enters_box (H : R.Equation h c V P M S K) (hB : R.LargeBox L P M B)
    (hQ : R.Lawful Q) (hm : ∀ᵐ u ∂Q, R.MinimizingPath h c V u) :
    ∀ᵐ u ∂Q, ∀ᶠ t in atTop, (u t).1.1 ∈ R.compactStates L P B := by
  filter_upwards [hm,R.fresh_grows hQ] with u hu hd
  have he : R.Controlled P M (fun j => (u j).2) (fun j => (u j).1) :=
    ⟨fun t => (hu t).1,fun t => (hu t).2.2.2,fun t => (hu t).2.1,
     fun t => (hu t).2.2.1.1,fun t => H.2.2.2.2 _ (hu t).2.1 _ (hu t).2.2.1⟩
  exact he.enters H.2.2.1 hB hd

end OWMR.Retail
