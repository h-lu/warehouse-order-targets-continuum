module

public import Solution.BandEntry

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s t : R.State L} {a b : R.Action}
    {u v h : ℝ} {C : R.Control L}

theorem strict_mix (hh : h ∈ R.rates)
    (ha : ∀ i, a.1 i ∈ Icc 0 (R.u i h)) (hb : ∀ i, b.1 i ∈ Icc 0 (R.u i h))
    (hs : a.1 ≠ b.1) (s t : R.State L) (hu : 0 < u) (hv : 0 < v) (he : u+v = 1) :
    R.cost h (u • s + v • t) (u • a + v • b) < u * R.cost h s a + v * R.cost h t b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  have hl := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => (R.convex_phi i h).2 (mem_univ (a.1 i)) (mem_univ (b.1 i)) hu.le hv.le he)
    ⟨i,Finset.mem_univ _,(R.strict_phi i hh).2 (ha i) (hb i) hi hu hv he⟩
  simp only [smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hl
  simp only [cost,allocationCost,front,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination hl - R.refCost h * he

def AffinePair (V : R.State L → ℝ) (s t : R.State L) :=
  V ((1/2:ℝ) • s + (1/2:ℝ) • t) = (1/2) * V s + (1/2) * V t

theorem affine_self (V : R.State L → ℝ) (s : R.State L) : R.AffinePair V s s := by
  rw [AffinePair,← add_smul,← add_mul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul,one_mul]

theorem Prepared.midpoint {R : Retail} {C : R.Control L} {s t : R.State L} {a b : R.Action}
    (H : R.Prepared h C) (hs : R.Reduced s) (ht : R.Reduced t)
    (ha : R.Optimal h C.c C.V s a) (hb : R.Optimal h C.c C.V t b)
    (he : R.AffinePair C.V s t) :
    R.cost h ((1/2:ℝ) • s + (1/2:ℝ) • t) ((1/2:ℝ) • a + (1/2:ℝ) • b) =
      (1/2:ℝ) * R.cost h s a + (1/2:ℝ) * R.cost h t b ∧
    ∀ D ∈ R.box, R.AffinePair C.V (R.nextState s a D) (R.nextState t b D) := by
  let u : ℝ := 1/2
  have hu : 0 ≤ u := by norm_num [u]
  have hv : u+u = 1 := by norm_num [u]
  have h₁ := R.continuous_after H.cont (fun _ hd => R.next_reduced hs ha.1 hd)
  have h₂ := R.continuous_after H.cont (fun _ hd => R.next_reduced ht hb.1 hd)
  have h₃ := H.convex.1 hs ht hu hu hv
  have h₄ := R.mix_allowed ha.1 hb.1 hu hu
  have h₅ := R.continuous_after H.cont (fun _ hd => R.next_reduced h₃ h₄ hd)
  have hi := R.day_difference h₅ ((continuousOn_const (c := u) |>.mul h₁).add
    (continuousOn_const (c := u) |>.mul h₂)) (fun D hd => by
      rw [R.mix_next _ _ _ _ hv]
      exact H.convex.2 (R.next_reduced hs ha.1 hd) (R.next_reduced ht hb.1 hd) hu hu hv)
  have hj := (R.integrable_on_day h₁).const_mul u
  have hk := (R.integrable_on_day h₂).const_mul u
  simp only [Pi.add_apply,Pi.mul_apply,integral_add hj hk,integral_const_mul] at hi
  have hm := (H.bellman.1 _ h₃ _ h₄).2
  have ha' := ha.2
  have hb' := hb.2
  have hc := R.mix_cost h s t a b hu hu hv
  unfold objective at hm ha' hb'
  unfold AffinePair at he
  unfold u at hc hm hi
  refine ⟨le_antisymm hc (by linarith [hi.1]),fun D hd => ?_⟩
  have h' := hi.2 (by linarith) D hd
  rw [R.mix_next _ _ _ _ (show (1/2:ℝ)+1/2 = 1 by norm_num)] at h'
  exact h'

end OWMR.Retail
