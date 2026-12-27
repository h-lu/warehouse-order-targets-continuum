module

public import Solution.CountableSlope

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h a r e c : ℝ} {V : R.State L → ℝ}
  {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

@[fun_prop] theorem cont_prefixTotals (L : ℕ+) (t : ℕ) :
    Continuous (R.prefixTotals L t) := by unfold prefixTotals; fun_prop

@[fun_prop] theorem cont_fromPast (a : ℝ) :
    Continuous (fromPast (L := L) a) := by
  unfold fromPast
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_finsetSum _ fun _ _ => by split <;> fun_prop)

def pastClamp (R : Retail) {L : ℕ+} (w : Tail L) : Tail L :=
  fun j => min R.total (max 0 (w j))

theorem clamp_mem (w : Tail L) : R.pastClamp w ∈ R.past L :=
  fun _ => ⟨le_min R.total_pos.le (le_max_left _ _),min_le_left _ _⟩

theorem clamp_eq {w : Tail L} (hw : w ∈ R.past L) : R.pastClamp w = w :=
  funext fun j => by simp only [pastClamp,max_eq_right (hw j).1,min_eq_right (hw j).2]

@[fun_prop] theorem cont_clamp : Continuous (R.pastClamp (L := L)) := by
  unfold pastClamp
  fun_prop

theorem X_first (L : ℕ+) (D : ℕ → R.Vec) :
    R.X L (fun j => D j.val) = (∑ k, R.prefixTotals L 1 D k) + ∑ i, D 0 i := by
  rw [X,Fin.sum_univ_eq_sum_range (fun k => ∑ i, D k i)]
  unfold prefixTotals
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ i, D (1+k) i)]
  conv_lhs => rw [← Nat.sub_add_cancel L.pos,Finset.sum_range_succ']
  simp [add_comm]

theorem first_smooth (a : ℝ) {F : Tail L → ℝ → ℝ} (hc : Continuous F.uncurry)
    (hv : ∀ w, ConvexOn ℝ univ (F w)) :
    ∀ᵐ D ∂R.stream, DifferentiableAt ℝ (F (R.prefixTotals L 1 D))
      (a + R.X L (fun j => D j.val)) := by
  let g := fun D => R.prefixTotals L 0 D
  let T := fun q : (ℕ → R.Vec) × (Fin 1 → R.Vec) =>
    (g q.1,a + (∑ k, g q.1 k) + ∑ i, q.2 0 i)
  have hm : Measurable T := by unfold T g; fun_prop
  have hp : ∀ᵐ q ∂R.stream.prod (R.words 1), DifferentiableAt ℝ (F (T q).1) (T q).2 := by
    refine (Measure.ae_prod_iff_ae_ae ((measurableSet_of_differentiableAt_with_param ℝ hc).preimage
      hm)).mpr (Eventually.of_forall fun D => ?_)
    have he := R.total_avoid_countable (a + ∑ k, g D k) (convex_countable (hv (g D)))
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 1 => R.day) (i := 0)
      (he.mono fun _ hd => not_not.mp hd)
  have hs := (Measure.measurePreserving_swap.comp (split_iid R.day 1)).quasiMeasurePreserving.ae hp
  filter_upwards [hs] with D hd
  rw [R.X_first,← add_assoc]
  have he : R.prefixTotals L 0 (fun j => D (1+j)) = R.prefixTotals L 1 D := by
    funext i; simp [prefixTotals]
  change DifferentiableAt ℝ (F (R.prefixTotals L 0 (fun j => D (1+j))))
    (a + (∑ k, R.prefixTotals L 0 (fun j => D (1+j)) k) + ∑ i, D 0 i) at hd
  rwa [he] at hd

end OWMR.Retail
