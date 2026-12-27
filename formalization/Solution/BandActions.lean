module

public import Solution.UniqueAction

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a : R.Action}
    {h : ℝ} {C : R.Control L} {x : ℕ → R.State L} {b : ℕ → R.Action}

theorem Prepared.closed_opt (H : R.Prepared h C)
    (hn : ∀ n, R.Reduced (x n) ∧ R.Optimal h C.c C.V (x n) (b n))
    (hx : Tendsto x atTop (𝓝 s)) (ha : Tendsto b atTop (𝓝 a)) :
    R.Optimal h C.c C.V s a := by
  have hg (n : ℕ) : (x n,b n) ∈ R.domain L := ⟨(hn n).1,(hn n).2.1⟩
  have hq : (s,a) ∈ R.domain L := (R.closed_reduced_graph L).mem_of_tendsto
    (hx.prodMk_nhds ha) (Eventually.of_forall hg)
  have h₁ := tendsto_const_nhds (x := C.c) |>.add (along H.cont hq.1 (fun n => (hn n).1) hx)
  have h₂ := along (R.objective_cont h H.cont) hq hg (hx.prodMk_nhds ha)
  exact ⟨hq.2,tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n => (hn n).2.2.symm))⟩

theorem InteriorActions.continuous (H : R.InteriorActions h C) : ContinuousOn C.f C.bandSet := by
  refine by_sequences (fun s hs x hx hl => subseq_criterion fun k hk => ?_)
  have hp := H.near.prepared
  have ho (j) := hp.opt (hx (k j)).1.1
  obtain ⟨a,j,hj,ha⟩ := R.choice_subseq (hl.comp hk) (b := fun n => C.f (x (k n)))
    (fun n => hp.eqn.choice (hx _).1.1 (ho n))
  have hb := hp.closed_opt (fun n => ⟨(hx (k (j n))).1.1,ho (j n)⟩)
    ((hl.comp hk).comp hj.tendsto_atTop) ha
  rw [H.unique hs hb (hp.opt hs.1.1)] at ha
  exact ⟨j,hj.tendsto_atTop,ha⟩

theorem InteriorActions.actions (H : R.InteriorActions h C) : R.BandActions h C := by
  have hn := H.near
  obtain ⟨ε,hε,he⟩ := H.margin
  exact ⟨hn.pos,hn.bound,hn.prepared.bandCompact,hn.nonempty,hn.near,
    fun _ => hn.enters,fun s hs => ⟨hs.1.1,fun a =>
      ⟨fun ha => H.unique hs ha (hn.prepared.opt hs.1.1),fun he => he.symm ▸ hn.prepared.opt hs.1.1⟩,
      fun _ => hn.update hs⟩,H.continuous,ε,hε,fun s hs => he _ hs _ (hn.prepared.opt hs.1.1)⟩

end OWMR.Retail
