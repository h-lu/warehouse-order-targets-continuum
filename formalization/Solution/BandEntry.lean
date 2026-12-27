module

public import Solution.PreparedControl

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {s : R.State L}
  {a : R.Action} {D : R.Vec} {u : R.Process L}

theorem Prepared.min_path (H : R.Prepared h C) (hs : R.Reduced s)
    {D : ℕ → R.Vec} (hd : ∀ j, D j ∈ R.box) : R.MinimizingPath h C.c C.V (C.trajectory s D) := by
  have he (n) : R.Reduced (C.walk s D n) := by
    induction n with
    | zero => exact hs
    | succ n ih => exact R.next_reduced ih (H.feasible ih) (hd n)
  exact fun t => ⟨hd t,he t,H.opt (he t),rfl⟩

theorem Prepared.path_in (H : R.Prepared h C) (hu : R.MinimizingPath h C.c C.V u)
    (hs : (u 0).1.1 ∈ C.X) (t : ℕ) : (u t).1.1 ∈ C.X := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    rw [(hu t).2.2.2]
    exact H.inv ih (hu t).2.2.1 (hu t).1

theorem band_later (R : Retail) {δ : ℝ} {L : ℕ+} {u : R.Process L} {t : ℕ}
    (hd : ∀ n, (u n).2 ∈ R.box) (hv : ∀ n, 0 ≤ (u n).1.2.1)
    (he : ∀ n, (u (n+1)).1.1 = R.nextState (u n).1.1 (u n).1.2 (u n).2)
    (hp : ∀ n, (u n).1.2.2 ≤ R.edge L + δ)
    (ht : (L:ℕ) ≤ t) : R.Profile (R.d + δ) (u t).1.1 ∧
      ∀ i, R.front (u t).1.1 - δ ≤ (u t).1.1.1 i := by
  have hx := R.profile_later (T := R.d + δ) (D := fun t => (u t).2)
    (x := fun t => (u t).1) hd he (fun n => by simpa only [LA,edge,sub_add_eq_add_sub] using hp n) ht
  refine ⟨hx,fun i => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  let j : Fin L := ⟨(L:ℕ)-1,Nat.sub_lt L.pos Nat.one_pos⟩
  have hw := R.X_coord (w := fun r : Fin L => (u (k+r.val)).2) (fun r => hd _) j i
  have he' := he (k+j.val)
  rw [show k+j.val+1 = (L:ℕ)+k by unfold j; simp; have := L.pos; omega] at he'
  have hf := R.front_shift (D := fun n => (u n).2) (u := fun n => (u n).1) he k
  rw [Nat.add_comm] at hf
  have hr : (u (k+j.val)).2 i ≤ (u ((L:ℕ)+k)).1.1.1 i := by
    rw [he']
    exact le_add_of_nonneg_left (hv _ i)
  have hp' := hp k
  unfold edge at hp'
  linarith [R.d_le i]

structure NearOrders (R : Retail) {L : ℕ+} (h : ℝ) (C : R.Control L) : Prop where
  prepared : R.Prepared h C
  pos : 0 < C.δ
  bound : C.δ < R.total - R.d
  near : ∀ s ∈ C.X, ∀ a, R.Optimal h C.c C.V s a → |a.2 - R.boundaryP s| < C.δ

namespace NearOrders
variable (H : R.NearOrders h C)
include H

theorem upper (hs : s ∈ C.X) (ha : R.Optimal h C.c C.V s a) :
    a.2 ≤ R.edge L + C.δ := by
  linarith [(abs_lt.mp (H.near _ hs _ ha)).2,(R.boundaryP_bounds s).2.2]

theorem enters (hu : R.MinimizingPath h C.c C.V u) (hs : (u 0).1.1 ∈ C.X) (t : ℕ) (ht : (L:ℕ) ≤ t) :
    (u t).1.1 ∈ C.bandSet := by
  have hx := H.prepared.path_in hu hs
  exact R.band_iff.mpr ⟨hx t,R.band_later (u := u) (fun n => (hu n).1)
    (fun n => (hu n).2.2.1.1.2) (fun n => (hu n).2.2.2)
    (fun n => H.upper (hx n) (hu n).2.2.1) ht⟩

theorem nonempty : C.bandSet.Nonempty := by
  obtain ⟨s,hs⟩ := H.prepared.nonempty
  have hu := H.prepared.min_path hs.1 (D := fun _ => R.A) (fun _ => ⟨R.A_nonneg,le_rfl⟩)
  exact ⟨_,H.enters hu hs _ le_rfl⟩

theorem inv (hs : s ∈ C.bandSet) (ha : R.Optimal h C.c C.V s a) (hd : D ∈ R.box) :
    R.nextState s a D ∈ C.bandSet :=
  R.band_next hs (H.upper hs.1 ha) ha.1.2 hd (H.prepared.inv hs.1 ha hd)

theorem update (hs : s ∈ C.bandSet) (hd : D ∈ R.box) : C.update s D ∈ C.bandSet :=
  H.inv hs (H.prepared.opt hs.1.1) hd

end NearOrders
end OWMR.Retail
