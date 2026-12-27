module

public import Solution.Extrapolate

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {l : ℝ}

/-- The differentiable continuation of a single charge, before repairing. -/
def alongCharge (R : Retail) (h : ℝ) (x : R.Pair L) (d : R.Out) (l : ℝ) : ℝ :=
  (∑ i, R.Gi i (R.u i h - x.2.1 i + l * R.ships d i)) + h * (R.out x 0 + l * d 0)

theorem alongCharge_zero (R : Retail) (h : ℝ) (x : R.Pair L) (d : R.Out) :
    R.alongCharge h x d 0 = R.cost h x.1 x.2 := by simp only [alongCharge,zero_mul,add_zero,R.cost_out]

theorem affine_deriv (x d : ℝ) : HasDerivAt (fun l => x + l * d) d 0 := by
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add x)

theorem alongCharge_deriv (R : Retail) (h : ℝ) (x : R.Pair L) (d : R.Out) :
    HasDerivAt (R.alongCharge h x d) (-((-h)*d 0 -
      ∑ i, deriv (R.Gi i) (R.u i h - x.2.1 i) * R.ships d i)) 0 := by
  rw [neg_sub,neg_mul,sub_neg_eq_add]
  refine HasDerivAt.fun_add (HasDerivAt.fun_sum fun i _ => ?_) ((affine_deriv _ _).const_mul _)
  have h₁ := affine_deriv (R.u i h - x.2.1 i) (R.ships d i)
  have h₂ := (R.diff_Gi i (R.u i h - x.2.1 i + 0 * R.ships d i)).hasDerivAt.comp 0 h₁
  simpa only [Function.comp_def,zero_mul,add_zero] using h₂

theorem ExactDirection.charge (E : R.ExactDirection u v n l) (h : ℝ) (hk : k < n) :
    R.cost h (R.perturbed l u v k).1.1 (R.perturbed l u v k).1.2 =
      R.alongCharge h (u k).1 (R.differences u v k) l := by
  obtain ⟨_,hr,ha⟩ := E.1 k hk
  rw [R.cost_out,alongCharge,sub_eq_iff_eq_add'.mp hr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_eq_iff_eq_add'.mp ha,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring

theorem ExactDirection.bound (E : R.ExactDirection u v n l) (hl : 0 < l) (hn : 1 ≤ n) :
    R.terminalBound u (R.perturbed l u v) n = l * R.terminalError u v n := by
  cases n with
  | zero => omega
  | succ k =>
    have ha := (E.1 k (Nat.lt_succ_self _)).2.2
    unfold terminalBound terminalError
    rw [Nat.add_sub_cancel,Nat.cast_succ,add_sub_cancel_right,mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [← Pi.sub_apply,ha,Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_of_pos hl]
    · apply Finset.sum_congr rfl
      intro j _
      rw [E.2 j,Nat.cast_succ,abs_mul,abs_neg,abs_of_pos hl]

namespace GridRun
variable (G : R.GridRun h C J u v)
include G

theorem derivative (n : ℕ) :
    Tendsto (fun l => (R.pathSum h (R.perturbed l u v) n - R.pathSum h u n) / l)
      (𝓝[>] 0) (𝓝 (-R.linearTerm h u v n)) := by
  let f := fun l => ∑ k ∈ Finset.range n, R.alongCharge h (u k).1 (R.differences u v k) l
  have hf : HasDerivAt f (-R.linearTerm h u v n) 0 := by
    rw [linearTerm,← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun k _ => R.alongCharge_deriv h _ _
  have he : f 0 = R.pathSum h u n := by simp only [f,alongCharge_zero,pathSum]
  apply ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf.hasDerivWithinAt).congr'
  filter_upwards [G.direction n] with l hl
  rw [slope_def_field,he,sub_zero]
  have hf' : f l = R.pathSum h (R.perturbed l u v) n :=
    Finset.sum_congr rfl fun k hk => (hl.charge h (Finset.mem_range.mp hk)).symm
  rw [hf']

theorem terminal_limit (hn : 1 ≤ n) :
    Tendsto (fun l => R.terminalBound u (R.perturbed l u v) n / l)
      (𝓝[>] 0) (𝓝 (R.terminalError u v n)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [G.direction n,self_mem_nhdsWithin] with l he hl
  rw [he.bound hl hn,mul_div_cancel_left₀ _ (ne_of_gt hl)]

end GridRun
end OWMR.Retail
