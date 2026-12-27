module

public import Solution.TailLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e c : ℝ} {V : R.State L → ℝ}
  {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec} {f : R.State L → R.Vec}
  {s : R.State L} {u : R.Vec}

theorem CapProblem.smooth (H : R.CapProblem h r e c V t l)
    (f : R.State L → R.Vec) (s : R.State L) :
    ∀ᵐ D ∂R.stream, DifferentiableAt ℝ
      (R.fixedM h (R.edge L + e) V (R.tail (R.fixedWalk (R.edge L + e) f s D L)))
      (R.front (R.fixedWalk (R.edge L + e) f s D L)) := by
  let a := R.edge L + e
  let g := fun w : Tail L => fromPast a (R.pastClamp w)
  let F := fun w => R.fixedM h a V (g w)
  have hg (w) : g w ∈ R.generated L a := ⟨_,R.clamp_mem w,rfl⟩
  have hc : Continuous F.uncurry :=
    H.splits.2.1.comp_continuous (f := fun q : Tail L × ℝ => (g q.1,q.2))
      (by unfold g; fun_prop) (fun _ => ⟨hg _,mem_univ _⟩)
  filter_upwards [R.first_smooth a hc (fun w => (H.splits.2.2 _ (hg w)).1),R.stream_ae] with D hd hD
  rw [R.receipt_tail,R.walk_front]
  unfold F g at hd
  rw [R.clamp_eq (R.prefix_mem hD L 1)] at hd
  exact hd

theorem walk_avoids (R : Retail) (a : ℝ) (f : R.State L → R.Vec) (s : R.State L) (b : ℝ) :
    ∀ᵐ D ∂R.stream, R.front (R.fixedWalk a f s D L) ≠ b := by
  have := nullSingleton_of_noAtoms (R.X_noAtoms L L.pos)
  have he : ∀ᵐ w ∂R.words L, R.X L w ≠ b-a :=
    ae_of_ae_map (R.cont_X L).measurable.aemeasurable (ae_avoid (μ := (R.words L).map (R.X L)) (b-a))
  have hm : MeasurePreserving (fun D : ℕ → R.Vec => fun j : Fin L => D j.val)
      R.stream (R.words L) := ⟨by fun_prop,R.stream_words Fin.val_injective⟩
  filter_upwards [hm.quasiMeasurePreserving.ae he] with D hd
  rw [R.walk_front]
  exact fun h => hd (by linarith)

theorem FixedValue.left_integrable {ν : Measure (R.State L)} [IsProbabilityMeasure ν]
    (G : R.FixedValue h a c V) (hx : ∀ᵐ x ∂ν, R.SlideRoom a L x) :
    Integrable (R.leftW h a V) ν := by
  obtain ⟨K,hK,hk⟩ := G.2.2.2.1
  have ht : ∀ᵐ x ∂ν, Tendsto (fun ε => R.variation a K V L ε x) (𝓝[<] 0)
      (𝓝 (h-R.leftW h a V x)) := hx.mono fun _ hs => G.left_limit hs K
  have hm ε : AEStronglyMeasurable (R.variation a K V L ε) ν :=
    (R.variation_meas G.cont _ _ _).aestronglyMeasurable
  have hi := aestronglyMeasurable_of_tendsto_ae _ hm ht
  have hj := Integrable.of_bound hi K (ht.mono fun x hl => le_of_tendsto hl.norm
    (Eventually.of_forall fun ε => R.variation_bound hK hk L ε x))
  simpa only [Pi.sub_def,sub_sub_cancel] using (integrable_const h).sub hj

theorem FixedSelector.left_on_stream (F : R.FixedSelector h a c V f)
    (G : R.FixedValue h a c V) (ha : a < 0) (hs : s ∈ R.fixedSet L a) (hb : a < R.back s) :
    Integrable (fun D => R.leftW h a V (R.fixedWalk a f s D L)) R.stream := by
  obtain ⟨Q,HQ,hm⟩ := F.walk_law ha.le hs
  have := HQ.1.1.1
  have hi := G.left_integrable (HQ.room ha hb)
  rw [hm] at hi
  exact hi.comp_measurable (F.walk_meas s L)

end OWMR.Retail
