module

public import Solution.OnBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {X : Set (R.State L)} {V : R.State L → ℝ}
  {w : ℕ → R.State L → ℝ} {β : ℕ → ℝ} {s : R.State L} {a : R.Action}

theorem next_limit (hX : IsClosed X) (hu : OnBounds X w V)
    (hw : ∀ n, ContinuousOn (w n) X) (hv : ContinuousOn V X)
    {x : ℕ → R.Pair L} {q : R.Pair L}
    (h : ∀ D ∈ R.box, R.nextState q.1 q.2 D ∈ X)
    (hn : ∀ n, ∀ D ∈ R.box, R.nextState (x n).1 (x n).2 D ∈ X)
    (hl : Tendsto x atTop (𝓝 q)) :
    Tendsto (fun n => ∫ D, w n (R.nextState (x n).1 (x n).2 D) ∂R.day)
      atTop (𝓝 (∫ D, V (R.nextState q.1 q.2 D) ∂R.day)) := by
  obtain ⟨B,hB⟩ := hl.norm.bddAbove_range
  obtain ⟨C,hC⟩ := hu.bounded hv hX (B := B+R.total) hw
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _)
    (fun n => R.day_ae.mono fun D hd => hC n _ (hn n D hd) ?_)
    (R.day_ae.mono fun D hd => hu.variable_point hv (fun n => hn n D hd) (h D hd) ?_)
  · exact (R.integrable_on_day ((hw n).comp
      (R.cont_nextState.comp (continuous_const (y := x n) |>.prodMk continuous_id)).continuousOn
        (fun _ hD => hn n _ hD))).aestronglyMeasurable
  · have hb : ‖x n‖ ≤ B := hB (mem_range_self n)
    exact R.norm_next ((norm_snd_le _).trans ((norm_fst_le _).trans hb))
      ((norm_snd_le _).trans hb) hd
  · exact (R.cont_nextState.tendsto (q,D)).comp (hl.prodMk_nhds tendsto_const_nhds)

theorem dp_avg_limit (h : ℝ) (hX : IsClosed X) (hu : OnBounds X w V)
    (hw : ∀ n, ContinuousOn (w n) X) (hv : ContinuousOn V X) (hβ : Tendsto β atTop (𝓝 1))
    {x : ℕ → R.Pair L} {q : R.Pair L}
    (h₀ : ∀ D ∈ R.box, R.nextState q.1 q.2 D ∈ X)
    (hn : ∀ n, ∀ D ∈ R.box, R.nextState (x n).1 (x n).2 D ∈ X)
    (hl : Tendsto x atTop (𝓝 q)) :
    Tendsto (fun n => R.dp h (β n) (w n) (x n).1 (x n).2)
      atTop (𝓝 (R.objective h V q.1 q.2)) := by
  have he := R.next_limit hX hu hw hv h₀ hn hl
  have ht := (((R.cont_cost h).tendsto q).comp hl).add (hβ.mul he)
  rw [one_mul] at ht
  exact ht

theorem shift_dp (h β m : ℝ) (hi : Integrable (fun D => V (R.nextState s a D)) R.day) :
    R.dp h β (fun x => V x - m) s a = R.dp h β V s a - β*m := by
  unfold dp
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  ring

theorem local_continuous {S K : ℝ → ℝ} (h : R.LocalBounds S K V) :
    ContinuousOn V {x | R.Reduced x} := by
  have he := local_equicontinuous (f := fun _ => V) (X := {x | R.Reduced x}) (K := K)
    (fun B hb => ⟨(h B hb).2.1,fun _ => (h B hb).2.2.2⟩)
  exact continuousOn_iff_continuous_domRestrict.mpr (he.continuous 0)

theorem local_limit {S K : ℝ → ℝ} (h : ∀ n, R.LocalBounds S K (w n))
    (hu : OnBounds {x | R.Reduced x} w V) :
    R.LocalBounds S K V := by
  intro B hb
  refine ⟨(h 0 B hb).1,(h 0 B hb).2.1,fun s hs hs' =>
    isClosed_Icc.mem_of_tendsto (hu.point hs) (Eventually.of_forall fun n =>
      (h n B hb).2.2.1 _ hs hs'),fun s t hs ht hs' ht' => ?_⟩
  exact le_of_tendsto ((hu.point hs).sub (hu.point ht)).abs
    (Eventually.of_forall fun n => (h n B hb).2.2.2 _ _ hs ht hs' ht')

end OWMR.Retail
