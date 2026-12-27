module

public import Solution.BandActions

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L}
  {g : ℝ → ℝ} {v : ℝ → R.State L → ℝ} {P B ρ : ℝ}
  {M S K : ℝ → ℝ} {I : Set ℝ}

theorem Interior.static_margin (H : R.Interior L) (hs : s ∈ R.band L P B 0) (i : Fin R.n) :
    R.u i (R.threshold L) - R.staticSplit (R.threshold L) (R.front s) i ∈
      Ioo 0 (R.endpoint i) := by
  have ht := R.thin_of_zero hs
  have hm := R.price_mem i (R.price_of_rate H.rate)
  have hu := (R.u_strict i hm (right_mem_Icc.mpr (hm.1.trans hm.2))
    (H.1.trans_le (R.Hmin_le i))).trans_eq (R.u_right i)
  rcases le_or_gt (R.front s) 0 with h|h
  · rw [R.static_zero H.rate h,Pi.zero_apply,sub_zero]
    exact ⟨R.u_pos i H.rate,hu⟩
  have hx := R.static_inside H.rate h
    (H.room.trans_le (sub_le_sub_left (max_le ht.2.1.front R.d_pos.le) _)) i
  exact ⟨sub_pos.mpr hx.2,(sub_lt_self _ hx.1).trans hu⟩

theorem Family.margins (H : R.Family I g v P M S K) (hi : R.Interior L)
    (hI : R.RateRange I) (hT : R.threshold L ∈ interior I)
    (hB : R.LargeBox L P M B) (hρ : 0 < ρ) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ i, ∀ h ∈ I, |h-R.threshold L| < δ →
      ∀ s ∈ R.band L P B δ, ∀ a, R.Optimal h (g h) (v h) s a →
        R.u i h - a.1 i ∈ Icc δ (R.endpoint i - δ) ∧
          (R.front s ≤ 0 → a.1 i < ρ) := by
  apply eventually_all.mpr
  intro i
  refine seq_eventually fun d hd hn => ?_
  have hn' n : ∃ h ∈ I, |h-R.threshold L| < d n ∧ ∃ s ∈ R.band L P B (d n),
      ∃ a, R.Optimal h (g h) (v h) s a ∧ ¬ (R.u i h - a.1 i ∈ Icc (d n) (R.endpoint i - d n) ∧
          (R.front s ≤ 0 → a.1 i < ρ)) := by
    simpa only [not_forall,not_imp,exists_prop] using hn n
  choose h hh he s hs a ha hf using hn'
  have ht : Tendsto h atTop (𝓝 (R.threshold L)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ => dist_nonneg)
        (fun n => by rw [Real.dist_eq]; exact (he n).le))
  have hc := (R.compact_box (H _ (hh 0)).1.2.2.1 hB.radius).1
  obtain ⟨x,_,j,hj,hx⟩ := hc.tendsto_subseq (x := s) (fun n => (hs n).1)
  have hd' := hd.comp hj.tendsto_atTop
  have hx' := R.band_closed_limit hx hd' (fun n => hs _)
  have ht' := ht.comp hj.tendsto_atTop
  have hv := (R.limiting_proof L hi I hI hT g v P M S K B H hB).2 _ _ (a ∘ j) _
    (fun n => ⟨hh _,(hs _).1,ha _⟩) ht' hx hx'
  have hu := tendsto_pi_nhds.mp hv i
  have hy := ((R.u_at i ⟨hi.rate.1,hi.1⟩).tendsto.comp ht').sub hu
  have hm := hi.static_margin hx' i
  have h₁ := hd'.eventually_lt hy hm.1
  have h₂ := hy.eventually_lt ((tendsto_const_nhds (x := R.endpoint i)).sub hd')
    (by rw [sub_zero]; exact hm.2)
  have h₃ : ∀ᶠ n in atTop, R.front (s (j n)) ≤ 0 → (a (j n)).1 i < ρ := by
    rcases le_or_gt (R.front x) 0 with h|h
    · rw [R.static_zero hi.rate h,Pi.zero_apply] at hu
      exact (hu.eventually (gt_mem_nhds hρ)).mono fun _ hn _ => hn
    · exact (((R.cont_front.tendsto _).comp hx).eventually
        (lt_mem_nhds h)).mono fun _ hn h' => False.elim (not_lt.mpr h' hn)
  obtain ⟨n,h₄,h₅,h₆⟩ := (h₁.and (h₂.and h₃)).exists
  exact hf (j n) ⟨⟨h₄.le,h₅.le⟩,h₆⟩

end OWMR.Retail
