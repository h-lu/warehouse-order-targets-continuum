module

public import Solution.LimitStep

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {V : R.State L → ℝ} {c h Γ : ℝ}
  {S K : ℝ → ℝ}

/-- A vanishing discount subsequence retaining the discounted Bellman equations. -/
structure Vanishing (h c : ℝ) (V : R.State L → ℝ) (S K : ℝ → ℝ)
    (β m : ℕ → ℝ) (v : ℕ → R.State L → ℝ) : Prop where
  mono : StrictMono β
  discount : ∀ n, β n ∈ Ico (1/2) 1
  limit : Tendsto β atTop (𝓝 1)
  facts : ∀ n, R.DiscountFacts h (β n) (m n) (v n)
  bounds : ∀ n, R.LocalBounds S K (fun s => v n s - m n)
  gain : Tendsto (fun n => (1-β n)*m n) atTop (𝓝 c)
  uniform : OnBounds {s | R.Reduced s} (fun n s => v n s - m n) V

theorem subseq_values {w : ℕ → R.State L → ℝ} (hw : ∀ n, R.LocalBounds S K (w n)) :
    ∃ V, ContinuousOn V {s | R.Reduced s} ∧ ∃ j : ℕ → ℕ, StrictMono j ∧
      OnBounds {s | R.Reduced s} (w ∘ j) V := by
  refine converge_subseq (R.closed_reduced L) (K := K) (fun B hB =>
    ⟨(hw 0 B hB).2.1,fun n => (hw n B hB).2.2.2⟩) (fun s hs => ⟨S ‖s‖,fun n => ?_⟩)
  have hb := (hw n ‖s‖ (norm_nonneg _)).2.2.1 s hs (norm_snd_le s)
  exact (abs_of_nonneg hb.1).le.trans hb.2

theorem vanishing (L : ℕ+) (hh : h ∈ R.rates)
    (hb : ∀ β ∈ Ico (1/2:ℝ) 1, ∀ (m : ℝ) (V : R.State L → ℝ), R.DiscountFacts h β m V →
      (1-β)*m ≤ Γ ∧ R.LocalBounds S K (fun s => V s - m)) :
    ∃ c V β m v, R.Vanishing (L := L) h c V S K β m v ∧ 0 ≤ c ∧ c ≤ Γ := by
  obtain ⟨b,hb₁,hb₂,hb₃⟩ := discounts_exist
  choose u f F hF hd hl using fun n => R.discount_proof L h hh _ (hb₂ n)
  have h n := hb _ (hb₂ n) _ _ (hd n)
  obtain ⟨c,hc,j,hj,ht⟩ := (isCompact_Icc (a := 0) (b := Γ)).tendsto_subseq
    (x := fun n => (1-b n)*u n) (fun n =>
      ⟨mul_nonneg (sub_nonneg.mpr (hb₂ n).2.le) (hd n).2.2.2.2.1,(h n).1⟩)
  obtain ⟨V,_,k,hk,hu⟩ := R.subseq_values (w := fun n s => f (j n) s - u (j n))
    (fun n => (h _).2)
  let l := j ∘ k
  have h' := hj.comp hk
  exact ⟨c,V,b ∘ l,u ∘ l,f ∘ l,⟨hb₁.comp h',fun _ => hb₂ _,hb₃.comp h'.tendsto_atTop,
    fun _ => hd _,fun _ => (h _).2,ht.comp hk.tendsto_atTop,hu⟩,hc⟩

namespace Vanishing
variable {R} {β m : ℕ → ℝ} {v : ℕ → R.State L → ℝ}
  {s : R.State L} {a : R.Action} (H : R.Vanishing h c V S K β m v)
include H

theorem discountLimit : R.DiscountLimit h c V :=
  ⟨β,v,m,H.mono,H.discount,H.limit,fun n s hs =>
    ⟨(H.facts n).nonneg hs,((H.facts n).2.2.2.2.2.1 s hs).2.2.1⟩,
    fun n => (H.facts n).2.2.2.1,H.gain,H.uniform⟩

theorem localBounds : R.LocalBounds S K V := R.local_limit H.bounds H.uniform

theorem nonneg (hs : R.Reduced s) : 0 ≤ V s :=
  ge_of_tendsto (H.uniform.point hs) (Eventually.of_forall fun n =>
    sub_nonneg.mpr ((H.facts n).lower hs))

theorem convex : ConvexOn ℝ {s | R.Reduced s} V :=
  H.uniform.convex (fun n => (H.facts n).1.sub (concaveOn_const _ (R.convex_reduced _)))

theorem lhs (hs : R.Reduced s) :
    Tendsto (fun n => v n s - β n*m n) atTop (𝓝 (c+V s)) := by
  refine (H.gain.add (H.uniform.point hs)).congr' (Eventually.of_forall fun n => ?_)
  dsimp; ring

theorem limit_dp {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {x : ℕ → R.Pair L} {q : R.Pair L} (hq : q ∈ R.domain L) (hx : ∀ n, x n ∈ R.domain L)
    (hl : Tendsto x atTop (𝓝 q)) :
    Tendsto (fun n => R.dp h (β (j n)) (v (j n)) (x n).1 (x n).2 - β (j n)*m (j n)) atTop
      (𝓝 (R.objective h V q.1 q.2)) := by
  refine (R.dp_avg_limit h (R.closed_reduced _) (H.uniform.seq hj)
    (fun _ => R.local_continuous (H.bounds _)) (R.local_continuous H.localBounds)
    (H.limit.comp hj) (fun _ hd => R.next_reduced hq.1 hq.2 hd)
    (fun n _ hd => R.next_reduced (hx n).1 (hx n).2 hd) hl).congr'
    (Eventually.of_forall fun n => ?_)
  exact R.shift_dp _ _ _ ((H.facts (j n)).test.int _ (hx n).1 _ (hx n).2)

theorem le (hs : R.Reduced s) (ha : R.Allowed s a) : c+V s ≤ R.objective h V s a :=
  le_of_tendsto_of_tendsto (H.lhs hs)
    (H.limit_dp (j := id) tendsto_id (q := (s,a)) ⟨hs,ha⟩ (x := fun _ => (s,a))
      (fun _ => ⟨hs,ha⟩) tendsto_const_nhds)
    (Eventually.of_forall fun n => sub_le_sub ((H.facts n).le hs ha) le_rfl)

theorem eq (hs : R.Reduced s) :
    ∃ a, R.CompactChoice s a ∧ c+V s = R.objective h V s a := by
  choose u hu he using fun n => (H.facts n).eq hs
  obtain ⟨a,ha,j,hj,hl⟩ := (R.choice_compact hs).tendsto_subseq (x := u) hu
  refine ⟨a,ha,tendsto_nhds_unique ((H.lhs hs).comp hj.tendsto_atTop) ?_⟩
  exact (H.limit_dp hj.tendsto_atTop (x := fun n => (s,u (j n))) (q := (s,a))
    ⟨hs,ha.1⟩ (fun _ => ⟨hs,(hu _).1⟩)
    (tendsto_const_nhds.prodMk_nhds hl)).congr' (Eventually.of_forall fun n =>
      congrArg (· - β (j n)*m (j n)) (he _).symm)

end Vanishing
end OWMR.Retail
