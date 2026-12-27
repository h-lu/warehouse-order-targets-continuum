module

public import Solution.LowPath

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {h : ℝ} {C : R.Control L} {J N T k t : ℕ}
  {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
  {D : ℕ → R.Vec} {x : ℕ → R.Pair L}

namespace LowPath
variable (P : R.LowPath D N x)
include P

theorem front_nonpos : R.front (x (N+(L:ℕ))).1 ≤ 0 := by
  rw [R.front_shift P.step,
    (P.period (j := N) (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)).1]
  have hs := (R.X_mem L (w := fun j => D (N+j.val)) (fun _ => P.box _)).2
  unfold LA; linarith

theorem last_retail : (x (N+(L:ℕ)+1)).1.1 = D (N+(L:ℕ)) := by
  obtain ⟨_,hv,he⟩ := P.period (j := N+(L:ℕ)) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [max_eq_right P.front_nonpos] at he
  have hz : (x (N+(L:ℕ))).2.1 = 0 :=
    le_antisymm (fun i => (R.coord_le_sum hv i).trans_eq he) hv
  simp only [P.step,nextState,hz,zero_add]

theorem pipeline : R.Profile 0 (x (N+(L:ℕ)+1)).1 := by
  intro j
  let n := (L:ℕ) - j.val
  let t := N + j.val + 1
  have hn : j.val+n = (L:ℕ) := by unfold n; omega
  have ht : N+(L:ℕ)+1 = t+n := by unfold t; omega
  have hp := (P.period (j := t) (Finset.mem_Ico.mpr
    ⟨by unfold t; omega,by unfold t; omega⟩)).1
  rw [ht,R.coord_shift P.step _ _ _ hn.le,dite_eq_right hn.not_lt,hp,LA]
  have hX : (∑ l ∈ Finset.range n, ∑ i, D (t+l) i) ≤ (n:ℝ)*R.total :=
    (Finset.sum_le_sum (fun l _ => R.sum_le_total (P.box (t+l)))).trans_eq (by simp)
  rw [show ((L:ℕ):ℝ) = j.val + (n:ℝ) by exact_mod_cast hn.symm]
  linarith

theorem band (H : R.Ready h C) : (x (N+(L:ℕ)+1)).1 ∈ C.bandSet := by
  have ht := P.through (j := N+(L:ℕ)+1) (by omega) le_rfl
  have hp := P.pipeline
  have h₁ := H.prep.ppos
  have h₂ := R.LA_pos L
  have h₃ := H.near.pos
  apply R.band_iff.mpr
  refine ⟨⟨⟨P.valid _,ht.1⟩,ht.2,R.profile_iff.mp (fun j => ?_),fun i => ?_⟩,fun j => ?_,fun i => ?_⟩
  · linarith [hp j]
  · rw [P.last_retail]
    exact ((R.coord_le_sum (P.box _).1 i).trans (R.sum_le_total (P.box _))).trans
      (by linarith [H.prep.large.radius])
  · linarith [hp j,R.d_pos]
  · exact (sub_nonpos.mpr (hp.front.trans h₃.le)).trans (ht.1 i)

end LowPath

theorem low_no_flow (P : R.LowPath ω.2 N (R.transformed h ξ π ω)) (j : ℕ) (hj : j < N) :
    (R.run ξ π ω j).2 = 0 := by
  have he : R.decode (R.transformed h ξ π ω j).1 (R.transformed h ξ π ω j).2 =
      (R.run ξ π ω j).2 := R.decode_encode _ _ _
  rw [← he,P.wait j hj]
  simp [decode,order,idleAction]

theorem Ready.grid_after (H : R.Ready h C) (hj : 2 ≤ J)
    (hξ : R.Valid ξ) (hd : R.InBox ω.2)
    (ht : ∀ j, N ≤ j ↔ ω ∈ R.filled z ‖R.project h ξ‖ (R.waitLength L) j)
    (hT : T = N+(L:ℕ)+1) :
    let π := C.gridRule h (H.grid_adapted hj)
    let u := R.transformed h ξ π ω
    ∀ k, u (T+k) = (C.rounded J (u T).1 (R.future z T ω) k).1 := by
  intro π u
  let s := (u T).1
  let D := R.future z T ω
  let v := C.rounded J s D
  have hp := C.low_path hj (H.grid_adapted hj) hξ hd ht
  have hs : s ∈ C.bandSet := by unfold s; rw [hT]; exact hp.band H
  have hD : R.InBox D := fun j => hd (T+j)
  have G : R.GridRun h C J (C.trajectory s D) v := H.grid_run hj hs hD
  have he := knows_entry ht π
  have act (k) (eq : (u (T+k)).1 = (v k).1.1) : (u (T+k)).2 = (v k).1.2 := by
    have hr : C.request h J (history R.step ξ π ω (T+k)) = (v k).1.2 := by
      rw [Control.request,ite_eq_left ((he _ _).mpr (by omega))]
      exact (H.grid_adapted hj).resume_eq k he hT
    have ha : (u (T+k)).2 = C.checked J (u (T+k)).1
        (C.request h J (history R.step ξ π ω (T+k))) := C.grid_rule_act _ _ _ _ _
    rw [ha,hr,eq]
    exact C.check_eq ⟨G.capped k,G.p_mem k⟩
  intro k
  have eq₁ : (u (T+k)).1 = (v k).1.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,show (u (T+k+1)).1 = _ from hp.step (T+k),act k ih,ih,G.right]
      rfl
  exact Prod.ext eq₁ (act k eq₁)

end OWMR.Retail
