module

public import Solution.Refill

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action}

theorem refill_tendsto {v : R.Vec} (hv : v ≤ s.1) (hf : R.front s ≤ ∑ i, v i)
    {x : ℕ → R.State L} (hx : ∀ n, R.Reduced (x n)) (hl : Tendsto x atTop (𝓝 s)) :
    Tendsto (fun n => R.refill (x n) v) atTop (𝓝 v) := by
  let u := fun n i => min (v i) ((x n).1 i)
  have hu (i) : Tendsto (fun n => u n i) atTop (𝓝 (v i)) := by
    have h : Tendsto (fun n => (x n).1 i) atTop (𝓝 (s.1 i)) :=
      (show Continuous (fun s : R.State L => s.1 i) by fun_prop).tendsto s |>.comp hl
    simpa only [min_eq_left (hv i),u] using (tendsto_const_nhds (x := v i)).min h
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hu i)
  have hx0 : Tendsto (fun n => max (R.front (x n) - ∑ i, u n i) 0) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,max_eq_right (sub_nonpos.mpr hf)] using
      (((R.cont_front.tendsto s).comp hl).sub hsum).max (tendsto_const_nhds (x := (0:ℝ)))
  have ht (n) := R.topUp_spec (hx n) (u := u n) (fun _ => min_le_right _ _)
  refine tendsto_pi_nhds.mpr fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hu i) (by simpa only [add_zero] using (hu i).add hx0)
    (fun n => (ht n).1 i) (fun n => ?_)
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => R.topUp (x n) (u n) j - u n j)
    (fun j _ => sub_nonneg.mpr ((ht n).1 j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, (ht n).2.2, ← max_sub_sub_right,sub_self,max_comm 0] at hle
  change R.topUp (x n) (u n) i ≤ u n i + _
  linarith

theorem closed_choice (L : ℕ+) :
    IsClosed {x : R.Pair L | R.Reduced x.1 ∧ R.CompactChoice x.1 x.2} :=
  ((R.closed_reduced L).preimage continuous_fst).inter ((R.closed_allowed L).inter
    (isClosed_le (R.cont_floor.comp continuous_fst) continuous_snd.snd))

theorem choice_norm (ha : R.CompactChoice s a) :
    ‖a‖ ≤ max ‖s‖ ((L:ℕ) * R.total) := by
  let M := max ‖s‖ ((L:ℕ) * R.total)
  have hM : ‖s‖ ≤ M := le_max_left _ _
  have h1 := (show ‖s.1‖ ≤ ‖s‖ by rw [Prod.norm_def]; exact le_max_left _ _).trans hM
  have h2 := (show ‖s.2‖ ≤ ‖s‖ by rw [Prod.norm_def]; exact le_max_right _ _).trans hM
  have hb : |R.back s| ≤ M := (norm_le_pi_norm s.2 ⟨_,Nat.sub_lt L.pos Nat.zero_lt_one⟩).trans h2
  rw [Prod.norm_def,Real.norm_eq_abs]
  refine max_le ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hM)).mpr (fun i => ?_))
    (abs_le.mpr ⟨le_trans (le_min (abs_le.mp hb).1 ?_) ha.2,ha.1.1.1.2.trans (abs_le.mp hb).2⟩)
  · rw [Real.norm_eq_abs,abs_of_nonneg (ha.1.2 i)]
    exact (ha.1.1.2 i).trans ((le_abs_self _).trans ((norm_le_pi_norm s.1 i).trans h1))
  · rw [neg_mul]
    exact neg_le_neg (le_max_right _ _)

theorem no_action (hs : R.Reduced s) : R.CompactChoice s (s.1,R.back s) :=
  ⟨⟨⟨⟨hs.1.1,le_rfl⟩,le_rfl⟩,hs.2⟩,min_le_left _ _⟩

theorem choice_compact (hs : R.Reduced s) : IsCompact {a | R.CompactChoice s a} := by
  refine (isCompact_closedBall (0:R.Action) (max ‖s‖ ((L:ℕ)*R.total))).of_isClosed_subset ?_
    fun a ha => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact R.choice_norm ha)
  simpa [hs] using (R.closed_choice L).preimage (show Continuous (fun a : R.Action => (s,a)) by fun_prop)

theorem compactChoice_proof : R.compactChoiceGoal := by
  intro L
  refine ⟨R.closed_choice _,fun B => ⟨max B ((L:ℕ)*R.total),fun _ _ hs _ ha =>
    (R.choice_norm ha).trans (max_le_max hs le_rfl)⟩,fun s hs =>
    ⟨R.choice_compact hs,⟨_,R.no_action hs⟩,?_⟩⟩
  intro a ha x hx hl
  let b := fun n => (R.refill (x n) a.1, max (R.floorP (x n)) (min a.2 (R.back (x n))))
  refine ⟨b,fun n => ?_,?_⟩
  · have had := (R.adjust_spec (hx n) (a := a) ha.1.2).1
    exact ⟨⟨⟨⟨had.1.1.1,max_le (min_le_left _ _) (min_le_right _ _)⟩,had.1.2⟩,had.2⟩,le_max_left _ _⟩
  · have hp := ((R.cont_floor.tendsto s).comp hl).max
      ((tendsto_const_nhds (x := a.2)).min ((R.cont_back.tendsto s).comp hl))
    rw [min_eq_left ha.1.1.1.2,max_eq_right ha.2] at hp
    exact (R.refill_tendsto ha.1.1.2 ha.1.1.1.1 hx hl).prodMk_nhds hp

end OWMR.Retail
