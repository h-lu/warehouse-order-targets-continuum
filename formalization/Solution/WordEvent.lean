module

public import Solution.Varying

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

theorem Lawful.window_law (H : R.Lawful Q) (n t : ℕ) :
    MeasurePreserving (R.window n t) Q (R.words n) := by
  have := H.1.1
  exact measurePreserving_snd.comp (R.fresh_window H.1 n t)

theorem Control.walk_slice (C : R.Control L) (s : R.State L) (d : ℕ → R.Vec)
    {n k : ℕ} (hk : k ≤ n) (t : ℕ) :
    C.walk s d (t+k) = C.after (C.walk s d t) (fun j : Fin n => d (t+j.val)) k := by
  rw [C.walk_add]
  exact C.walk_agree (fun j hj => by simp [hj.trans_le hk]) rfl

theorem Ready.stationary_on (H : R.Ready h C) (hu : R.Minimizes h μ)
    (hq : R.Stationary μ Q) :
    ∀ᵐ u ∂Q, ∀ t, (u t).1.1 ∈ C.bandSet ∧ (u t).1.2 = C.f (u t).1.1 := by
  apply ae_all_iff.mpr
  intro t
  have he := H.on_graph hu
  rw [← hq.2.1 t] at he
  exact ae_of_ae_map (measurable_pi_apply t).fst.aemeasurable he

theorem Ready.window_path (H : R.Ready h C) (hu : R.Minimizes h μ)
    (hq : R.Stationary μ Q) (n t : ℕ) :
    ∀ᵐ u ∂Q, (u t).1.1 ∈ C.bandSet ∧ ∀ k ≤ n,
      (u (t+k)).1 = (C.after (u t).1.1 (R.window n t u) k,
        C.f (C.after (u t).1.1 (R.window n t u) k)) := by
  filter_upwards [H.stationary_on hu hq,H.stationary_path hu hq] with u he hp
  refine ⟨(he t).1,fun k hk => ?_⟩
  let D := fun j => (u j).2
  have hs (j) : (u j).1.1 = C.walk (u 0).1.1 D j :=
    congrArg (fun p => p.1.1) (congrFun hp.2 j)
  exact Prod.ext (by dsimp only; rw [hs (t+k),hs t,C.walk_slice _ _ hk t]; rfl)
    (by dsimp only; rw [(he _).2,hs (t+k),hs t,C.walk_slice _ _ hk t]; rfl)

theorem Varying.event (A : R.Varying W) (H : R.Ready h C) (hu : R.Minimizes h μ)
    (hq : R.Stationary μ Q) (ht : C.m+W.k ≤ t) :
    0 < Q (W.event t) ∧ ∀ᵐ u ∂Q, u ∈ W.event t →
      W.κ ≤ R.order (u (t-W.k)).1.1 (u (t-W.k)).1.2 ∧
      W.κ ≤ R.order (u t).1.1 (u t).1.2 ∧
      (u t).1.2.2 = W.P (R.window (C.m+W.k) (t-(C.m+W.k)) u) := by
  let n := C.m+W.k
  let j := t-n
  have hp := (hq.1.window_law n j).measure_preimage W.rect_closed.measurableSet.nullMeasurableSet
  refine ⟨A.mass.trans_eq hp.symm,?_⟩
  filter_upwards [H.window_path hu hq n j] with u hv hw
  have hs := hv.1
  have hm := hv.2 C.m (Nat.le_add_right _ _)
  have hn := hv.2 n le_rfl
  rw [show j+C.m = t-W.k by unfold j n; omega] at hm
  rw [Nat.sub_add_cancel ht] at hn
  obtain ⟨x,_,hx,he⟩ := A.start hw
  rw [hm,hn]
  exact ⟨by rw [he _ hs]; exact hx,A.finish hw hs⟩

end OWMR.Retail
