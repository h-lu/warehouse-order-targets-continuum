module

public import Solution.UniformPerturbation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}
  {w : R.Process L} {l B : ℝ}

theorem terminal_nn (R : Retail) (u w : R.Process L) (n : ℕ) : 0 ≤ R.terminalBound u w n :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem bound_of_pairs (hb : ∀ k ≤ n, ‖(w k).1 - (u k).1‖ ≤ B) :
    R.terminalBound u w n ≤ ((R.n:ℝ) + ((L:ℕ):ℝ)) * B := by
  rw [terminalBound,add_mul]
  apply add_le_add
  · refine (Finset.sum_le_sum (g := fun _ => B) fun i _ => ?_).trans_eq (by simp)
    exact (norm_le_pi_norm ((w (n-1)).1 - (u (n-1)).1).2.1 i).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans (hb (n-1) (by omega))))
  · refine (Finset.sum_le_sum (g := fun _ => B) fun j _ => ?_).trans_eq (by simp)
    exact (norm_le_pi_norm ((w n).1 - (u n).1).1.2 j).trans
      ((norm_snd_le _).trans ((norm_fst_le _).trans (hb n le_rfl)))

theorem sum_of_pairs {a : NNReal}
    (ha : LipschitzWith a (fun x : R.Pair L => R.cost h x.1 x.2))
    (hb : ∀ k < n, ‖(w k).1 - (u k).1‖ ≤ B) :
    |R.pathSum h w n - R.pathSum h u n| ≤ (n:ℝ) * (a * B) := by
  rw [pathSum,pathSum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => a * B) fun i hi => ?_).trans_eq (by simp))
  exact (ha.norm_sub_le (w i).1 (u i).1).trans
    (mul_le_mul_of_nonneg_left (hb i (Finset.mem_range.mp hi)) a.coe_nonneg)

theorem Control.uniform_perturb (C : R.Control L) (h : ℝ) (J n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u v, R.GridRun h C J u v → ∀ l : ℝ, 0 ≤ l →
      (∀ k ≤ n, ‖(R.perturbed l u v k).1 - (u k).1‖ ≤ B*l) ∧
      R.terminalBound u (R.perturbed l u v) n +
        |R.pathSum h (R.perturbed l u v) n - R.pathSum h u n| ≤ B*l := by
  obtain ⟨a,ha⟩ := R.lip_charge (L := L) h
  obtain ⟨b,hb,hU⟩ := C.uniform_prefix h J n
  let c := ((R.n:ℝ)+((L:ℕ):ℝ))*b + (n:ℝ)*(a*b)
  refine ⟨max b c,lt_max_of_lt_left hb,fun u v G l hl => ?_⟩
  have H := hU u v G l hl
  refine ⟨fun k hk => (H _ hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right b c) hl)
  exact (add_le_add (bound_of_pairs H)
    (sum_of_pairs (u := u) (w := R.perturbed l u v) (n := n) ha (fun k hk => H k hk.le))).trans_eq
      (by unfold c; ring)

theorem perturbation_proof (R : Retail) : R.perturbationGoal := by
  intro L h C H J hj n hn F
  constructor
  · intro l _
    have A := H.reference_adapted.perturb (H.grid_adapted hj) l
    exact ⟨A,A.positive⟩
  obtain ⟨B,hB,hU⟩ := C.uniform_perturb h J n
  refine ⟨B,hB,fun s hs D hd => ?_⟩
  have G := H.grid_run hj hs hd
  refine ⟨?_,G.direction n,G.derivative n,G.terminal_limit hn⟩
  intro l hl w x
  have P : R.Possible s w := perturbed_possible (u := C.trajectory s D)
    hs.1.1.1 (C.rounded J s D) l
  have A := P.clipped_run hs.1.1 hd
  have U := hU _ _ G _ hl.1.le
  exact ⟨P,P.clipped_possible hs.1.1 hd,fun k =>
    ⟨A.reduced k,A.allowed k,P.clipped_pipes k,P.clipped_cost H.prep.rate k⟩,
    fun k hk => U.1 k hk.le,P.terminal_le G.reference (fun _ => rfl) hn,U.2⟩

end OWMR.Retail
