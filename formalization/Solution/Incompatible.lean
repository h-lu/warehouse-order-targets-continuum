module

public import Solution.NearOpt

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ} {h a : ℝ}

theorem conflict_gap (hL : 0 < L) (hh : h ∈ R.rates) (ha : R.BestReceipt L h a)
    {i : Fin R.n} {w : Fin (L+1) → R.Vec} (hi : w (Fin.last L) i = 0)
    (hin : ∀ v v', R.Split h (a + R.X L (fun j => w j.castSucc)) v →
      R.Split h (a + R.X L (fun j => w j.succ)) v' → v i < v' i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.ball w ε, R.Obstructs L h a ε x := by
  by_contra hn
  simp only [Obstructs] at hn
  push Not at hn
  obtain ⟨δ,_,hpos,hδ⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose W hw p q v z hv hz hl hr hs hg using fun n => hn (δ n) (hpos n)
  have hW : Tendsto W atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hδ (fun _ => dist_nonneg) (fun n => (Metric.mem_ball.mp (hw n)).le))
  let X := fun y : Fin (L+1) → R.Vec => R.X L (fun j => y j.castSucc)
  let Y := fun y : Fin (L+1) → R.Vec => R.X L (fun j => y j.succ)
  have hX : Continuous X := (R.cont_X L).comp (by fun_prop :
    Continuous (fun y : Fin (L+1) → R.Vec => fun j : Fin L => y j.castSucc))
  have hY : Continuous Y := (R.cont_X L).comp (by fun_prop :
    Continuous (fun y : Fin (L+1) → R.Vec => fun j : Fin L => y j.succ))
  obtain ⟨u,φ,hφ,hu,hsu⟩ := R.regret_subseq (v := v) (p := p) hL hh ha
    (hX.continuousAt.tendsto.comp hW) hδ (fun n => ⟨hv n,hl n⟩) (fun n =>
      (le_add_of_nonneg_right (R.regret_nonneg hh ha (q n) (hr n))).trans (hg n).le)
  obtain ⟨u',ψ,hψ,hu',hsu'⟩ := R.regret_subseq (v := z ∘ φ) (p := q ∘ φ) hL hh ha
    ((hY.continuousAt.tendsto.comp hW).comp hφ.tendsto_atTop) (hδ.comp hφ.tendsto_atTop)
    (fun n => ⟨hz (φ n),hr (φ n)⟩) (fun n =>
      (le_add_of_nonneg_left (R.regret_nonneg hh ha (p (φ n)) (hl (φ n)))).trans (hg (φ n)).le)
  have hlast := ((continuous_apply (Fin.last L)).continuousAt.tendsto.comp hW).comp
    (hφ.comp hψ).tendsto_atTop
  have hle : u' ≤ u + w (Fin.last L) := le_of_tendsto_of_tendsto' hu'
    ((hu.comp hψ.tendsto_atTop).add hlast) (fun n => hs (φ (ψ n)))
  exact (hin _ _ hsu hsu').not_ge (by simpa [hi] using hle i)

theorem incompatible_proof : R.incompatibleGoal := by
  intro L hL h hh a ha he
  obtain ⟨i,w,hi,hw,h0,hl,hb⟩ := R.conflict_point hL hh ha he
  obtain ⟨ε,hε,hx⟩ := R.conflict_gap hL hh ha hl hb.2.2.2
  have hm : w ∈ (R.words (L+1)).support := by rwa [R.words_support]
  exact ⟨i,w,hi,hw,h0,hl,hb,ε,Metric.ball w ε,hε,Metric.isOpen_ball,Metric.mem_ball_self hε,
    (Measure.mem_support_iff_forall w).mp hm _ (Metric.ball_mem_nhds _ hε),hx⟩

end OWMR.Retail
