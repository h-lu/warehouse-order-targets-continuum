module

public import Solution.SegmentStep

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

theorem stream_tail (R : Retail) (t : ℕ) :
    MeasurePreserving (fun D : ℕ → R.Vec => fun n => D (t+n)) R.stream R.stream :=
  measurePreserving_snd.comp (split_iid R.day t)

namespace Ready
variable (H : R.Ready h C) (hs : R.ResetState C s) (hl : R.LocalConstancy C s)
include H hs hl

theorem next_level {d : ℕ → R.Vec} (hd : ∀ j, d j ∈ R.box) (hn : C.m ≤ n) :
    (C.f (C.walk s d (n+1))).2 = min (C.fullLevel s) ((C.f (C.walk s d n)).2 + ∑ i, d n i) := by
  have hw : (fun j : Fin n => d j.val) ∈ R.wordBox n := fun _ => hd _
  rw [Control.walk,C.walk_word s d n,H.segment_cap hs hl hw _ (hd n),H.level_after hs hl hw hn]

theorem lock_level {d : ℕ → R.Vec} (hd : ∀ j, d j ∈ R.box) (hn : C.m < n)
    (hq : 0 < C.q (C.walk s d n)) :
    ∀ j ≥ n, (C.f (C.walk s d j)).2 = C.fullLevel s := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    cases n with
    | zero => omega
    | succ n =>
      have he := H.next_level hs hl hd (n := n) (by omega)
      rw [Control.q,order,sub_pos,Control.walk,Control.update,R.next_back] at hq
      exact he.trans (min_eq_left (le_of_not_gt (fun h =>
        hq.ne (he.trans (min_eq_right h.le)))))
  | succ j hj ih =>
    rw [H.next_level hs hl hd (hn.le.trans hj),ih,min_eq_left (le_add_of_nonneg_right
      (R.sum_nonneg (hd j).1))]

theorem locked_stream :
    ∀ᵐ d ∂R.stream, ∀ᶠ j in atTop, (C.f (C.walk s d j)).2 = C.fullLevel s := by
  filter_upwards [R.stream_ae,(R.stream_tail 1).quasiMeasurePreserving.ae H.eventually_good]
    with d hd hg
  obtain ⟨k,hk⟩ := hg
  have hw : (fun j : Fin C.m => d (1+k+j.val)) ∈ C.goodWord := by
    simpa only [Nat.add_assoc] using hk
  obtain ⟨x,_,hx,he⟩ := H.merge _ hw
  have hp : 0 < C.q (C.walk s d (1+k+C.m)) := by
    rw [C.walk_block,he _ (H.walk_in hs.1 hd _)]
    exact hx
  exact eventually_atTop.mpr ⟨_,H.lock_level hs hl hd (by omega) hp⟩

theorem locked_band :
    ∀ᵐ d ∂R.stream, ∀ x ∈ C.bandSet,
      ∀ᶠ j in atTop, C.walk x d j ∈ C.bandSet ∧ (C.f (C.walk x d j)).2 = C.fullLevel s := by
  filter_upwards [H.locked_stream hs hl,R.stream_ae,H.eventually_good] with d hm hd hg x hx
  obtain ⟨k,hk⟩ := hg
  filter_upwards [hm,eventually_ge_atTop (k+C.m)] with j hj hn
  exact ⟨H.walk_in hx hd _,by rw [H.synchronizes hx hs.1 hd hk hn,hj]⟩

end Ready
end OWMR.Retail
