module

public import Solution.Feedback

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {a : ℝ} {s t : R.State L} {v : R.Vec} {D : R.Vec}

theorem fixed_iff :
    s ∈ R.fixedSet L a ↔ R.Reduced s ∧ a ≤ R.back s ∧ R.Profile (R.LA L) s := by
  have h := R.profile_iff (s := s) (P := 0)
  simp only [zero_add] at h
  exact and_congr Iff.rfl (and_congr Iff.rfl h.symm)

theorem fixed_closed (L : ℕ+) (a : ℝ) : IsClosed (R.fixedSet L a) := by
  unfold fixedSet
  simp only [ofPred_and,ofPred_forall]
  exact (R.closed_reduced L).inter ((isClosed_le continuous_const R.cont_back).inter
    (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const))

theorem fixed_zero (ha : a ≤ 0) (L : ℕ+) : (0 : R.State L) ∈ R.fixedSet L a :=
  ⟨R.zero_reduced _,ha,(R.reset_zero L).2.2⟩

theorem fixed_convex (a : ℝ) (L : ℕ+) : Convex ℝ (R.fixedSet L a) := by
  intro s hs t ht u v hu hv he
  refine ⟨R.convex_reduced _ hs.1 ht.1 hu hv he,?_,fun i => ?_⟩
  · change a ≤ u * R.back s + v * R.back t
    exact (show a = u*a + v*a by rw [← add_mul,he,one_mul]).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hs.2.1 hu) (mul_le_mul_of_nonneg_left ht.2.1 hv))
  · refine (add_le_add (mul_le_mul_of_nonneg_left (hs.2.2 i) hu)
      (mul_le_mul_of_nonneg_left (ht.2.2 i) hv)).trans_eq ?_
    rw [← add_mul,he,one_mul]

theorem fixed_next (ha : a ≤ 0) (hs : s ∈ R.fixedSet L a)
    (hv : R.Allowed s (v,a)) (hd : D ∈ R.box) :
    R.nextState s (v,a) D ∈ R.fixedSet L a := by
  refine R.fixed_iff.mpr ⟨R.next_reduced hs.1 hv hd,?_,
    R.profile_next (R.fixed_iff.mp hs).2.2 (by simpa using ha) hd⟩
  rw [R.next_back]
  exact le_add_of_nonneg_right (R.sum_nonneg hd.1)

theorem fixed_pipe (ha : -R.LA L < a) (hs : s ∈ R.fixedSet L a) :
    ‖s.2‖ ≤ R.LA L := by
  refine (pi_norm_le_iff_of_nonneg (R.LA_pos L).le).mpr fun i =>
    abs_le.mpr ⟨ha.le.trans (hs.2.1.trans (R.back_le_at hs.1.1 i)),?_⟩
  exact (R.front_le_at hs.1.1 i).trans (R.fixed_iff.mp hs).2.2.front

/-- A continuous extension device for the value and selector, used only
off the fixed-coordinate domain. -/
def retractPipe (a : ℝ) (s : R.State L) : R.State L :=
  (s.1,fun j => min ((((L:ℕ):ℝ)-j.val)*R.total) (max a (s.2 j)))

@[fun_prop] theorem cont_retract (a : ℝ) : Continuous (R.retractPipe (L := L) a) := by
  unfold retractPipe
  fun_prop

theorem retract_eq (hs : s ∈ R.fixedSet L a) : R.retractPipe a s = s :=
  Prod.ext rfl (funext fun j => by
    simp only [retractPipe,max_eq_right (hs.2.1.trans (R.back_le_at hs.1.1 j)),
      min_eq_right (hs.2.2 j)])

theorem retract_mem (ha : a ≤ 0) (hs : R.Reduced s) : R.retractPipe a s ∈ R.fixedSet L a := by
  refine ⟨⟨⟨(min_le_right _ _).trans (max_le (ha.trans (R.sum_nonneg hs.2)) hs.1.1),
    fun i j hij => ?_⟩,hs.2⟩,?_,fun i => min_le_left _ _⟩
  · exact min_le_min (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (Nat.cast_le.mpr hij) _) R.total_pos.le) (max_le_max le_rfl (hs.1.2 hij))
  · exact le_min (ha.trans ((R.reset_zero L).2.2 _)) (le_max_left _ _)

end OWMR.Retail
