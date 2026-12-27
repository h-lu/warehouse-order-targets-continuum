module

public import Solution.PairGrowth

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {l B : ℝ}

theorem GridRun.perturb_step (G : R.GridRun h C J u v) (hl : 0 ≤ l)
    {a b : NNReal} (ha : LipschitzWith a (R.signals (L := L)))
    (hb : LipschitzWith b (fun x : R.State L × (ℝ × R.Out) => R.repair x.1 x.2))
    (hs : ‖R.perturbedState l u v k - (u k).1.1‖ ≤ B*l) :
    ‖(R.perturbed l u v k).1 - (u k).1‖ ≤
      (max B ((b:ℝ) * max B ((a:ℝ) * C.spanBound J k))) * l := by
  have hp : ‖R.proposed l (u k).1 (v k).1 - R.signals (u k).1‖ ≤ (a * C.spanBound J k) * l := by
    rw [GridRun.proposal_norm,abs_of_nonneg hl,mul_comm l]
    exact mul_le_mul_of_nonneg_right ((ha.norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (G.pair_norm k) a.coe_nonneg)) hl
  have hr := hb.norm_sub_le (R.perturbedState l u v k,R.proposed l (u k).1 (v k).1)
    ((u k).1.1,R.signals (u k).1)
  dsimp only at hr
  rw [R.repair_same (G.reference.allowed k).1] at hr
  rw [Prod.norm_def,max_mul_of_nonneg _ _ hl]
  refine max_le_max hs (hr.trans ?_)
  rw [Prod.norm_def,mul_assoc,max_mul_of_nonneg _ _ hl]
  exact mul_le_mul_of_nonneg_left (max_le_max hs hp) b.coe_nonneg

namespace Control
variable (C) (h)

theorem uniform_pair (J : ℕ) (k : ℕ) : ∃ B : ℝ, 0 < B ∧
    ∀ u v, R.GridRun h C J u v → ∀ l : ℝ, 0 ≤ l →
      ‖(R.perturbed l u v k).1 - (u k).1‖ ≤ B*l := by
  obtain ⟨a,ha⟩ := R.lip_signals (L := L)
  obtain ⟨b,hb⟩ := R.lip_repair (L := L)
  have step (B : ℝ) (hB : 0 < B) (j : ℕ)
      (hs : ∀ u v, R.GridRun h C J u v → ∀ l : ℝ, 0 ≤ l →
        ‖R.perturbedState l u v j - (u j).1.1‖ ≤ B*l) :
      ∃ B : ℝ, 0 < B ∧ ∀ u v, R.GridRun h C J u v → ∀ l : ℝ, 0 ≤ l →
        ‖(R.perturbed l u v j).1 - (u j).1‖ ≤ B*l :=
    ⟨_,lt_max_of_lt_left hB,fun u v G l hl => G.perturb_step hl ha hb (hs u v G l hl)⟩
  induction k with
  | zero =>
    refine step 1 zero_lt_one _ fun u v G l hl => ?_
    rw [perturbedState,sub_self,norm_zero,one_mul]; exact hl
  | succ k ih =>
    obtain ⟨B,hB,ih⟩ := ih
    refine step B hB _ fun u v G l hl => ?_
    rw [perturbedState,G.left]
    exact (R.next_nonexp (R.perturbed l u v k).1 (u k).1 (u k).2).trans (ih _ _ G _ hl)

theorem uniform_prefix (J : ℕ) (n : ℕ) : ∃ B : ℝ, 0 < B ∧
    ∀ u v, R.GridRun h C J u v → ∀ l : ℝ, 0 ≤ l →
      ∀ k ≤ n, ‖(R.perturbed l u v k).1 - (u k).1‖ ≤ B*l := by
  choose B hB hb using fun k => C.uniform_pair h J k
  refine ⟨∑ k ∈ Finset.range (n+1), B k,Finset.sum_pos (fun i _ => hB i)
    (Finset.nonempty_range_iff.mpr (by omega)),fun u v G l hl k hk => ?_⟩
  exact (hb k u v G l hl).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_range.mpr (by omega))) hl)

end Control
end OWMR.Retail
