module

public import Solution.Warmup

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {N : ℕ} {D : ℕ → R.Vec}
  {x : ℕ → R.Pair L} {f : R.State L → R.Action}

structure WarmPath (f : R.State L → R.Action) (D : ℕ → R.Vec) (N : ℕ)
    (x : ℕ → R.Pair L) : Prop where
  box : ∀ j, D j ∈ R.box
  step : ∀ j, (x (j+1)).1 = R.nextState (x j).1 (x j).2 (D j)
  valid : ∀ j, R.PhysicalState (x j).1
  ready : ∀ i, ‖(x 0).1‖ ≤ R.cumulative D N i
  wait : ∀ j < N, (x j).2 = ((x j).1.1,R.back (x j).1)
  reset : ∀ j, N ≤ j → j < N+(L:ℕ)+1 → R.ready 0 (x j).1 → (x j).2 = R.reset (x j).1
  use : ∀ j, N+(L:ℕ)+1 ≤ j → R.Reduced (x j).1 → (x j).2 = f (x j).1

theorem warm_path {h c : ℝ} {V : R.State L → ℝ} (hf : R.Selector h c V f)
    {ξ : R.Stock L} (hξ : R.Valid ξ) {ω : z.Ω × (ℕ → R.Vec)} (hd : ∀ t, ω.2 t ∈ R.box)
    (ht : ∀ j, N ≤ j ↔ ω ∈ R.filled z ‖R.project h ξ‖ (R.waitLength L) j) :
    R.WarmPath f ω.2 N (R.transformed h ξ (R.prepRule h f hf.1) ω) := by
  let π : R.Policy L z := R.prepRule h f hf.1
  let x := R.transformed h ξ π ω
  have he (j k) : R.begun h k (history R.step ξ π ω j) ↔ N+k ≤ j := by
    rw [R.begun_history,← ht]; omega
  have ha (j) : (x j).2 = R.prep h f (history R.step ξ π ω j) := R.encode_decode _ _ _
  have hs (j) : R.project h (history R.step ξ π ω j).1 = (x j).1 := rfl
  refine ⟨hd,R.transformed_step _ _ _ _,fun j =>
    R.physical_project _ (R.safe_valid hξ (R.prep_safe hf) ω j),((ht N).mp le_rfl).2,
    fun j hj => ?_,fun j hj hj' hr => ?_,fun j hj hr => ?_⟩
  · change (x j).2 = ((x j).1.1,R.back (x j).1)
    rw [ha]
    simp [prep,he,hs,hj.not_ge,show ¬ N+((L:ℕ)+1) ≤ j by omega]
  · change (x j).2 = R.reset (x j).1
    change R.ready 0 (x j).1 at hr
    rw [ha]
    simp [prep,he,hs,hj,hr,show ¬ N+((L:ℕ)+1) ≤ j by omega]
  · change (x j).2 = f (x j).1
    change R.Reduced (x j).1 at hr
    rw [ha]
    simp [prep,he,hs,hr,show N+((L:ℕ)+1) ≤ j by omega]

namespace WarmPath
variable {R} (H : R.WarmPath f D N x)
include H

theorem waiting {j} (hj : j ≤ N) :
    (x j).1.1 = (x 0).1.1 + R.cumulative D j ∧
    R.back (x j).1 = R.back (x 0).1 + ∑ i, R.cumulative D j i := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hr,hb⟩ := ih (by omega)
    rw [H.step,H.wait _ hj,R.next_back,R.cum_step]
    simp only [nextState,hr,hb,Pi.add_apply,Finset.sum_add_distrib,add_assoc,and_self]

theorem entry : R.ready 0 (x N).1 := by
  obtain ⟨hr,hb⟩ := H.waiting le_rfl
  rw [Retail.ready,hr,hb]
  obtain ⟨i⟩ := R.index_exists
  refine ⟨fun j => ?_,?_⟩
  · change 0 ≤ (x 0).1.1 j + R.cumulative D N j
    linarith [(neg_le_abs _).trans ((norm_le_pi_norm (x 0).1.1 j).trans
      ((norm_fst_le _).trans (H.ready j)))]
  · have he := (neg_le_abs _).trans ((R.back_norm (x 0).1).trans ((norm_snd_le _).trans
      ((H.ready i).trans (R.coord_le_sum (R.cum_nonneg H.box _) i))))
    linarith

theorem through {j} (hj : N ≤ j) (hj' : j ≤ N+(L:ℕ)+1) : R.ready 0 (x j).1 := by
  induction j, hj using Nat.le_induction with
  | base => exact H.entry
  | succ j hj ih =>
    have hp := ih (by omega)
    have hr : R.Reduced (x j).1 := ⟨H.valid _,hp.1⟩
    rw [H.step,H.reset _ hj hj' hp,Retail.ready,R.next_back]
    exact ⟨(R.next_reduced hr (R.reset_spec hr hp.2).1 (H.box _)).2,
      add_nonneg le_rfl (R.sum_nonneg (H.box j).1)⟩

theorem period {j} (hj : j ∈ Finset.Ico N (N+(L:ℕ)+1)) :
    (x j).2.2 = 0 ∧ 0 ≤ (x j).2.1 ∧ (∑ i, (x j).2.1 i) = max (R.front (x j).1) 0 := by
  obtain ⟨ht,ht'⟩ := Finset.mem_Ico.mp hj
  have he := H.through ht ht'.le
  rw [H.reset _ ht ht' he]
  have hr := R.reset_spec ⟨H.valid _,he.1⟩ he.2
  exact ⟨rfl,hr.1.2,hr.2⟩

theorem after {h c : ℝ} {V : R.State L → ℝ} (hf : R.Selector h c V f) (j : ℕ)
    (hj : N+(L:ℕ)+1 ≤ j) : R.Reduced (x j).1 ∧ (x j).2 = f (x j).1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have hr := (H.through (Nat.le_add_right _ _ |>.trans (Nat.le_succ _)) le_rfl).1
    exact ⟨⟨H.valid _,hr⟩,H.use _ le_rfl ⟨H.valid _,hr⟩⟩
  | succ k hk ih =>
    have he : R.Reduced (x (k+1)).1 := by
      rw [H.step,ih.2]
      exact R.next_reduced ih.1 (hf.2 _ ih.1).1 (H.box _)
    exact ⟨he,H.use _ (hk.trans (Nat.le_succ _)) he⟩

end WarmPath
end OWMR.Retail
