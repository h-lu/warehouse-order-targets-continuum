module

public import Solution.Regularity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

theorem project_r (h : ℝ) (ξ : R.Stock L) (i : Fin R.n) :
    (R.project h ξ).1 i = R.u i h - R.x ξ i := rfl

theorem project_b (h : ℝ) (ξ : R.Stock L) (j : Fin L) :
    (R.project h ξ).2 j = (∑ i, (R.project h ξ).1 i) - ξ.1 - heads ξ.2.2.1 j.val := rfl

theorem project_front (h : ℝ) (ξ : R.Stock L) :
    R.front (R.project h ξ) = (∑ i, (R.project h ξ).1 i) - ξ.1 := by
  rw [front,R.project_b]
  simp

theorem project_back (h : ℝ) (ξ : R.Stock L) :
    R.back (R.project h ξ) = R.U h - R.E ξ := by
  unfold back
  rw [R.project_b, heads_full _ le_rfl,E]
  simp_rw [R.project_r, Finset.sum_sub_distrib,U]
  ring

theorem physical_project (h : ℝ) {ξ : R.Stock L} (hξ : R.Valid ξ) :
    R.PhysicalState (R.project h ξ) := by
  constructor
  · rw [R.project_front]
    exact sub_le_self _ hξ.1
  intro i j hij
  rw [R.project_b, R.project_b]
  exact sub_le_sub_left (heads_mono hξ.2.1 hij) _

@[simp] theorem encode_decode (h : ℝ) (ξ : R.Stock L) (a : R.Action) :
    R.encode h ξ (R.decode (R.project h ξ) a) = a := by
  simp [encode,decode,order]

@[simp] theorem decode_encode (h : ℝ) (ξ : R.Stock L) (q : R.Flow) :
    R.decode (R.project h ξ) (R.encode h ξ q) = q := by
  simp [encode,decode,order]

theorem order_encode (h : ℝ) (ξ : R.Stock L) (q : R.Flow) :
    R.order (R.project h ξ) (R.encode h ξ q) = q.1 := sub_sub_cancel _ _

theorem encode_back (h : ℝ) (ξ : R.Stock L) (q : R.Flow) :
    (R.encode h ξ q).2 = R.U h - (R.E ξ + q.1) := by
  simp only [encode, R.project_back, sub_add_eq_sub_sub]

theorem encode_y (h : ℝ) (ξ : R.Stock L) (q : R.Flow) (i : Fin R.n) :
    R.u i h - (R.encode h ξ q).1 i = R.y ξ q i := by
  simp only [encode,Pi.sub_apply,R.project_r,y,Pi.add_apply]
  ring

theorem encode_W (h : ℝ) (ξ : R.Stock L) (q : R.Flow) :
    R.W ξ q = (∑ i, (R.encode h ξ q).1 i) - R.front (R.project h ξ) := by
  rw [R.project_front]
  simp only [W,encode,Pi.sub_apply,Finset.sum_sub_distrib]
  ring

theorem decode_W (h : ℝ) (ξ : R.Stock L) (a : R.Action) :
    R.W ξ (R.decode (R.project h ξ) a) = (∑ i, a.1 i) - R.front (R.project h ξ) := by
  rw [R.encode_W h, R.encode_decode]

theorem shifted_cost (h : ℝ) (ξ : R.Stock L) (q : R.Flow) :
    R.shifted h ξ q = R.cost h (R.project h ξ) (R.encode h ξ q) := by
  rw [cost,R.allocation_identity,shifted, R.encode_W h]
  simp_rw [R.encode_y]
  exact add_comm _ _

theorem feasible_decode (h : ℝ) (ξ : R.Stock L) (a : R.Action) :
    R.Feasible ξ (R.decode (R.project h ξ) a) ↔ R.Capped (R.project h ξ) a := by
  rw [Feasible,R.decode_W]
  simp only [decode,order,sub_nonneg,Capped,Free]
  tauto

theorem capped_encode (h : ℝ) {ξ : R.Stock L} {q : R.Flow} (hq : R.Feasible ξ q) :
    R.Capped (R.project h ξ) (R.encode h ξ q) :=
  (R.feasible_decode _ _ _).mp (by rwa [R.decode_encode])

theorem step_r (h : ℝ) (ξ : R.Stock L) (q : R.Flow) (D : R.Vec) :
    (R.project h (R.step ξ q D)).1 = (R.encode h ξ q).1 + D := by
  ext i
  rw [R.project_r, R.x_step, Pi.sub_apply, ← R.encode_y h, Pi.add_apply]
  ring

theorem step_b (h : ℝ) (ξ : R.Stock L) (q : R.Flow) (D : R.Vec) (j : Fin L) :
    (R.project h (R.step ξ q D)).2 j =
      (if hj : j.val + 1 < (L:ℕ) then (R.project h ξ).2 ⟨j.val + 1, hj⟩ else
        (R.encode h ξ q).2) + ∑ i, D i := by
  rw [R.project_b, R.step_r]
  simp only [step,Pi.add_apply,Finset.sum_add_distrib]
  have hw := R.encode_W h ξ q
  rw [R.project_front] at hw
  have hk := heads_advance ξ.2.2.1 q.1 j.val
  split_ifs with hj
  · rw [ite_eq_right (by omega)] at hk
    rw [R.project_b]
    dsimp only
    linarith
  · rw [ite_eq_left (by omega), heads_full ξ.2.2.1 (by omega)] at hk
    have he : (R.encode h ξ q).2 =
        (∑ i, (R.project h ξ).1 i) - ξ.1 - (∑ k, ξ.2.2.1 k) - q.1 := by
      simp only [encode,back,R.project_b,heads_full _ le_rfl]
    linarith

theorem project_step (h : ℝ) (ξ : R.Stock L) (q : R.Flow) (D : R.Vec) :
    R.project h (R.step ξ q D) = R.nextState (R.project h ξ) (R.encode h ξ q) D :=
  Prod.ext (R.step_r h ξ q D) (funext (R.step_b h ξ q D))

end OWMR.Retail
