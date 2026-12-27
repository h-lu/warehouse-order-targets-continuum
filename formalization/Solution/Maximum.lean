module

public import Solution.FixedIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a c : ℝ} {V W : R.State L → ℝ}
  {s : R.State L} {v : R.Vec}

theorem Constructed.cont (H : R.Constructed h c V) : ContinuousOn V {s | R.Reduced s} := by
  choose K hk hl using H.2.2.2.2
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((local_equicontinuous (f := fun _ => V) (X := {s | R.Reduced s}) (K := K)
      (fun B _ => ⟨hk B,fun _ => hl B⟩)).continuous 0)

def maximalGap (R : Retail) {L : ℕ+} (a : ℝ) (V W : R.State L → ℝ) : Set (R.State L) :=
  {s ∈ R.fixedSet L a | ∀ t ∈ R.fixedSet L a, V t - W t ≤ V s - W s}

namespace FixedValue
variable (H : R.FixedValue h a c W) (G : R.Constructed h c V)
include H G

theorem maximum (ha : a ∈ Ioo (-R.LA L) 0) :
    (R.maximalGap a V W).Nonempty ∧ IsClosed (R.maximalGap a V W) := by
  let K := R.fixedSet L a ∩ Metric.closedBall 0 (R.LA L + R.total)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_left (R.fixed_closed L a)
  have hn : K.Nonempty := ⟨0,R.fixed_zero ha.2.le L,Metric.mem_closedBall_self
    (add_nonneg (R.LA_pos L).le R.total_pos.le)⟩
  have hv : ContinuousOn V (R.fixedSet L a) := G.cont.mono fun _ hx => hx.1
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hn ((hv.sub H.cont).mono inter_subset_left)
  have hub (s) (hs : s ∈ R.fixedSet L a) : V s - W s ≤ V x - W x := by
    obtain ⟨f,_,he⟩ := H.2.2.2.2.1
    have hf := he s hs
    have h₁ := (G.2.1.1 _ hs.1 _ hf.1).2
    have h₂ : ∀ D ∈ R.box, R.nextState s (f s,a) D ∈ K := fun D hd =>
      ⟨R.fixed_next ha.2.le hs hf.1 hd,by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact R.fixed_next_norm ha hs hf.1 (H.cap hs hf) hd⟩
    have hd := (R.objective_difference h (hv.mono inter_subset_left) (H.cont.mono inter_subset_left)
      h₂ (k := V x - W x) (fun _ hy => hm hy)).1
    linarith [hf.2]
  refine ⟨⟨x,hx.1,hub⟩,?_⟩
  have he : R.maximalGap a V W = {s ∈ R.fixedSet L a | V x - W x ≤ (V-W) s} :=
    Set.ext fun s => ⟨fun h => ⟨h.1,h.2 x hx.1⟩,fun h => ⟨h.1,fun t ht => (hub t ht).trans h.2⟩⟩
  rw [he]
  exact (R.fixed_closed _ _).isClosed_le continuousOn_const (hv.sub H.cont)

theorem keeps (ha : a ≤ 0) (hs : s ∈ R.maximalGap a V W) (hv : R.FixedMin h a c W s v) :
    R.Optimal h c V s (v,a) ∧ ∀ D ∈ R.box, R.nextState s (v,a) D ∈ R.maximalGap a V W := by
  have hn := fun D (hd : D ∈ R.box) => R.fixed_next ha hs.1 hv.1 hd
  have hl := (G.2.1.1 _ hs.1.1 _ hv.1).2
  have he := R.objective_difference h (G.cont.mono (show R.fixedSet L a ⊆ {s | R.Reduced s} from fun _ hx => hx.1)) H.cont hn hs.2
  refine ⟨⟨hv.1,by linarith [hv.2,he.1]⟩,fun D hd => ⟨hn D hd,fun t ht => ?_⟩⟩
  exact (hs.2 t ht).trans_eq (he.2 (by linarith [hv.2]) _ hd).symm

end FixedValue
end OWMR.Retail
