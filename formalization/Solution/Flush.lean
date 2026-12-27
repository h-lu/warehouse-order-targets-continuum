module

public import Solution.Prepared

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem empty_pipe {l : ℕ+} {N : ℕ} (a : ℕ → Pipe l) (q : ℕ → ℝ)
    (ha : ∀ t, a (t+1) = advance (a t) (q t))
    (hn : (l:ℕ) ≤ N) (hz : ∀ j < N, q j = 0) : a N = 0 := by
  have hr (j : ℕ) (hj : j ≤ N) (i : Fin ((l:ℕ)-1)) (hi : (l:ℕ)-1 ≤ i.val + j) :
      a j i = 0 := by
    induction j generalizing i with
    | zero => omega
    | succ j ih =>
      rw [ha,hz _ hj]
      change Fin.snoc (α := fun _ => ℝ) (a j) 0 i.succ = 0
      by_cases h : i.val + 1 < (l:ℕ)-1
      · let k : Fin ((l:ℕ)-1) := ⟨i.val+1,h⟩
        rw [show i.succ = k.castSucc from Fin.ext rfl,Fin.snoc_castSucc]
        exact ih (by omega) _ (by simp [k]; omega)
      · rw [show i.succ = Fin.last _ from Fin.ext (by simp; omega),Fin.snoc_last]
  exact funext fun i => hr N le_rfl i (by omega)

variable (R : Retail) {L : ℕ+} {z : Seed} {N : ℕ} {D : ℕ → R.Vec}
  {x : ℕ → R.Pair L} {f : R.State L → R.Action}

theorem flushed {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
    (hn : R.waitLength L ≤ N) (hz : ∀ j < N, (R.run ξ π ω j).2 = 0) :
    (R.run ξ π ω N).1.2.2.1 = 0 ∧ (R.run ξ π ω N).1.2.2.2 = 0 := by
  refine ⟨empty_pipe (fun t => (R.run ξ π ω t).1.2.2.1) (fun t => (R.run ξ π ω t).2.1)
    (fun _ => rfl) (le_trans (le_max_left _ _) hn) (fun j hj => by rw [hz j hj]; rfl),?_⟩
  ext i k
  exact congrFun (empty_pipe (fun t => (R.run ξ π ω t).1.2.2.2 i)
    (fun t => (R.run ξ π ω t).2.2 i) (fun _ => rfl)
    ((R.lead_le_longest _).trans ((le_max_right _ _).trans hn))
    (fun j hj => by rw [hz j hj]; rfl)) k

theorem no_flow {h : ℝ} {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
    (H : R.WarmPath f ω.2 N (R.transformed h ξ π ω)) (j : ℕ) (hj : j < N) :
    (R.run ξ π ω j).2 = 0 := by
  have he : R.decode (R.transformed h ξ π ω j).1 (R.transformed h ξ π ω j).2 =
      (R.run ξ π ω j).2 := R.decode_encode _ _ _
  rw [← he,H.wait j hj]
  simp [decode,order]

namespace WarmPath
variable {R} (H : R.WarmPath f D N x)
include H

theorem norm : ‖(x (N+(L:ℕ)+1)).1‖ ≤ (((L:ℕ):ℝ)+1)*R.total := by
  have hf (k : ℕ) (hk : k ≤ 1) :
      R.front (x (N+k+(L:ℕ))).1 ≤ R.volumeCap L := by
    rw [R.front_shift H.step,
      (H.period (j := N+k) (Finset.mem_Ico.mpr ⟨by omega,by have := L.pos; omega⟩)).1,zero_add]
    exact (R.X_mem L (fun _ => H.box _)).2
  have ht := H.through (j := N+(L:ℕ)+1) (by omega) le_rfl
  rw [Prod.norm_def,add_mul,one_mul]
  have hp := R.volumeCap_pos L
  have hq := R.total_pos
  change max _ _ ≤ R.volumeCap L + R.total
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (add_nonneg hp.le hq.le)).mpr fun i => ?_)
  · rw [H.step]
    obtain ⟨_,hv,he⟩ := H.period (j := N+(L:ℕ)) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    refine (norm_add_le _ _).trans (add_le_add ((pi_norm_le_iff_of_nonneg hp.le).mpr
      (fun i => ?_)) (R.norm_day (H.box _)))
    exact (abs_of_nonneg (hv i)).le.trans ((R.coord_le_sum hv i).trans
      (he.le.trans (max_le (hf 0 (by omega)) hp.le)))
  · have h := hf 1 le_rfl
    rw [show N+1+(L:ℕ) = N+(L:ℕ)+1 by omega] at h
    exact (abs_of_nonneg (ht.2.trans (R.back_le_at (H.valid _) i))).le.trans
      ((R.front_le_at (H.valid _) i).trans (h.trans (le_add_of_nonneg_right hq.le)))

end WarmPath
end OWMR.Retail
