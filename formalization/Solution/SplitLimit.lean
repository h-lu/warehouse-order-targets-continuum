module

public import Solution.OpenMinimum

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e b : ℝ} {V : R.State L → ℝ} {ζ : Tail L}
  {v w : R.Vec} {l : Tail L → ℝ → R.Vec}

def Splitting (R : Retail) {L : ℕ+} (h a : ℝ) (V : R.State L → ℝ)
    (l : Tail L → ℝ → R.Vec) := ∀ ζ ∈ R.generated L a, ∀ b, R.OpenSplit h a V ζ b (l ζ b)

theorem approximate_total {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 b))
    (hw : 0 ≤ w) (hb : b ≤ ∑ i, w i) :
    ∃ y : ℕ → R.Vec, Tendsto y atTop (𝓝 w) ∧ ∀ n, 0 ≤ y n ∧ x n ≤ ∑ i, y n i := by
  let f := fun n => R.allAt (max (x n - b) 0)
  have hf (n) : 0 ≤ f n := R.all_nonneg (le_max_right _ _)
  refine ⟨fun n => w + f n,?_,fun n => ⟨add_nonneg hw (hf n),?_⟩⟩
  · have hl : Tendsto f atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => by
      simpa [f,allAt] using ((hx.sub_const b).max (tendsto_const_nhds (x := 0)))
    simpa using hl.const_add w
  · let i : Fin R.n := ⟨0,by have := R.two; omega⟩
    have hl : x n - b ≤ ∑ j, f n j :=
      (le_max_left _ (0:ℝ)).trans (Finset.single_le_sum (f := f n) (fun _ _ => hf n _)
        (Finset.mem_univ i))
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    linarith

theorem SmallOffset.splitting (H : R.SmallOffset L h r e) (S : R.Detailed (R.edge L + e) e V) :
    ∃ l, R.Splitting h (R.edge L + e) V l := by
  choose! l hl using fun ζ (hζ : ζ ∈ R.generated L (R.edge L + e)) => H.open_exists S hζ
  exact ⟨l,hl⟩

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (S : R.Detailed (R.edge L + e) e V)
include H S

theorem open_closed {x : ℕ → Tail L × ℝ} {q : Tail L × ℝ} {y : ℕ → R.Vec}
    (hq : q.1 ∈ R.generated L (R.edge L + e)) (hx : ∀ n, (x n).1 ∈ R.generated L (R.edge L + e))
    (hl : Tendsto x atTop (𝓝 q)) (hy : Tendsto y atTop (𝓝 v))
    (hm : ∀ n, R.OpenSplit h (R.edge L + e) V (x n).1 (x n).2 (y n)) :
    R.OpenSplit h (R.edge L + e) V q.1 q.2 v := by
  have hn := ge_of_tendsto hy (Eventually.of_forall fun n => (hm n).nonneg)
  have ht := le_of_tendsto_of_tendsto hl.snd_nhds (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_pi_nhds.mp hy i) (Eventually.of_forall fun n => (hm n).total)
  refine ⟨hn,ht,fun w hw hb => ?_⟩
  obtain ⟨z,hz,hz'⟩ := approximate_total hl.snd_nhds hw hb
  have hc := H.J_cont S.cont
  exact le_of_tendsto_of_tendsto
    (along hc (s := (q.1,v)) ⟨hq,hn⟩ (x := fun n => ((x n).1,y n))
      (fun n => ⟨hx n,(hm n).nonneg⟩) (hl.fst_nhds.prodMk_nhds hy))
    (along hc (s := (q.1,w)) ⟨hq,hw⟩ (x := fun n => ((x n).1,z n))
      (fun n => ⟨hx n,(hz' n).1⟩) (hl.fst_nhds.prodMk_nhds hz))
    (Eventually.of_forall fun n => (hm n).least _ (hz' n).1 (hz' n).2)

theorem open_subseq (E : R.Splitting h (R.edge L + e) V l)
    {x : ℕ → Tail L × ℝ} {q : Tail L × ℝ}
    (hq : q.1 ∈ R.generated L (R.edge L + e)) (hx : ∀ n, (x n).1 ∈ R.generated L (R.edge L + e))
    (hl : Tendsto x atTop (𝓝 q)) :
    ∃ v, ∃ (j : ℕ → ℕ), StrictMono j ∧ Tendsto (fun n => l (x (j n)).1 (x (j n)).2) atTop (𝓝 v) ∧
      R.OpenSplit h (R.edge L + e) V q.1 q.2 v := by
  obtain ⟨B,hB⟩ := hl.snd_nhds.bddAbove_range
  have hu (n) := E _ (hx n) (x n).2
  obtain ⟨v,_,j,hj,ht⟩ := (isCompact_Icc (a := 0) (b := R.allAt (max B e))).tendsto_subseq
    (x := fun n => l (x n).1 (x n).2) (fun n => ⟨(hu n).nonneg,fun i =>
      ((hu n).bound S H.rate H.nonneg (hx n) i).trans
        (max_le_max (hB (mem_range_self n)) le_rfl)⟩)
  exact ⟨v,j,hj,ht,H.open_closed S hq (x := x ∘ j) (fun _ => hx _) (hl.comp hj.tendsto_atTop)
    ht (fun _ => hu _)⟩

end SmallOffset
end OWMR.Retail
