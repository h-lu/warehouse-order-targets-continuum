module

public import Solution.ExpandWord

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

def Control.positiveAt (C : R.Control L) (s : R.State L) (k : ℕ) (κ : ℝ)
    (v : Fin (C.m+k) → R.Vec) : Prop :=
  (∀ j : Fin C.m, v (j.castAdd k) ∈ C.U) ∧ κ ≤ C.q (C.after s v C.m) ∧
    κ ≤ C.q (C.after s v (C.m+k))

theorem append_dist {v x : Fin n → R.Vec} (u : Fin m → R.Vec) {ε : ℝ} (he : dist v x < ε) :
    dist (Fin.append u v) (Fin.append u x) < ε := by
  have hp := dist_nonneg.trans_lt he
  refine (dist_pi_lt_iff hp).mpr fun j => ?_
  by_cases hj : j.val < m
  · rw [show j = Fin.castAdd n (⟨j.val,hj⟩ : Fin m) from rfl,Fin.append_left,Fin.append_left,dist_self]
    exact hp
  · let i : Fin n := ⟨j.val-m,by omega⟩
    rw [show j = Fin.natAdd m i from Fin.ext (Nat.add_sub_of_le (not_lt.mp hj)).symm,Fin.append_right,
      Fin.append_right]
    exact (dist_pi_lt_iff hp).mp he _

namespace Ready
variable (H : R.Ready h C)
include H

theorem positive_window (hs : s ∈ C.bandSet)
    {v : Fin (C.m+k) → R.Vec} (hv : v ∈ R.wordBox (C.m+k))
    (hu : ∀ j : Fin C.m, v (j.castAdd k) ∈ C.U)
    (hm : 0 < C.q (C.after s v C.m)) (hk : 0 < C.q (C.after s v (C.m+k))) :
    ∃ κ ε : ℝ, 0 < κ ∧ 0 < ε ∧
      ∀ x ∈ R.wordBox (C.m+k), dist x v < ε → C.positiveAt s k κ x := by
  obtain ⟨κ,hp,hl⟩ := exists_between (lt_min hm hk)
  have hg : ∀ᶠ x in 𝓝[R.wordBox (C.m+k)] v, ∀ j : Fin C.m, x (j.castAdd k) ∈ C.U :=
    eventually_all.mpr fun j => eventually_nhdsWithin_of_eventually_nhds
      ((continuous_apply (j.castAdd k)).continuousAt.tendsto
        ((R.open_rectangle _ _).mem_nhds (hu j)))
  have h₁ := (H.q_word_cont hs (Nat.le_add_right C.m k) v hv).tendsto.eventually
    (eventually_gt_nhds (lt_min_iff.mp hl).1)
  have h₂ := (H.q_word_cont hs le_rfl v hv).tendsto.eventually (eventually_gt_nhds (lt_min_iff.mp hl).2)
  obtain ⟨ε,he,hr⟩ := Metric.mem_nhdsWithin_iff.mp (hg.and (h₁.and h₂))
  exact ⟨κ,ε,hp,he,fun x hx hd => let ⟨h₃,h₄,h₅⟩ := hr ⟨hd,hx⟩
    ⟨h₃,h₄.le,h₅.le⟩⟩

theorem change_window (hs : R.ResetState C s) (hn : R.NoConstant L h) :
    ∃ (k : ℕ) (κ ε : ℝ) (v x y : Fin (C.m+k) → R.Vec) (j : Fin (C.m+k)) (i : Fin R.n),
      1 ≤ k ∧ 0 < κ ∧ C.m ≤ j.val ∧ R.InnerWord x ∧ R.InnerWord y ∧ R.SingleChange x y j i ∧
      (C.f (C.after s x (C.m+k))).2 ≠ (C.f (C.after s y (C.m+k))).2 ∧
      dist x v < ε ∧ dist y v < ε ∧
      ∀ z ∈ R.wordBox (C.m+k), dist z v < ε → C.positiveAt s k κ z := by
  have hu := H.varies hn hs
  unfold LocalConstancy at hu
  push Not at hu
  obtain ⟨k,hk,w,hw,hq,hf⟩ := hu
  obtain ⟨u,hg,hr⟩ := hs.2.2
  have hi : R.InnerWord u := fun j i => ⟨(mul_pos (by norm_num) H.rect.pos).trans
    ((H.rect.side i).1.trans (hg j i).1), (hg j i).2.trans (H.rect.side i).2.2⟩
  have ht := hr s hs.1
  have he (v : Fin k → R.Vec) : C.after s (Fin.append u v) (C.m+k) = C.after s v k := by
    rw [C.after_append,ht]
  have hv := R.box_append hi.mem hw
  obtain ⟨κ,ε,hκ,hε,hz⟩ := H.positive_window hs.1 hv (fun j => by rw [Fin.append_left]; exact hg j)
    (by rw [C.after_append_first,ht]; exact hs.2.1) (by rw [he]; exact hq)
  obtain ⟨x,y,j,i,E,hxy,hx,hy,hx',hy'⟩ :=
    one_near_change hw (H.p_cont hs.1 le_rfl) (not_eventually.mpr hf) hε
  exact ⟨k,κ,ε,_,_,_,_,i,hk,hκ,Nat.le_add_right _ _,hi.append hx,hi.append hy,E.append u,
    by rw [he,he]; exact hxy,append_dist u hx',append_dist u hy',hz⟩

end Ready
end OWMR.Retail
