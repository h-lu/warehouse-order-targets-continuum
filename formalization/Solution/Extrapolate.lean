module

public import Solution.PerturbedPath

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h p e : ℝ} {C : R.Control L} {J : ℕ}
  {s t : R.State L} {D : ℕ → R.Vec} {u v : R.Process L} {k n : ℕ}

/-- Signed affine continuation through the first argument. -/
def extra {X : Type} [SMul ℝ X] [Add X] (l : ℝ) (x y : X) :=
  (1+l) • x + (-l) • y

theorem extra_sub {X : Type} [AddCommGroup X] [Module ℝ X] (l : ℝ) (x y : X) :
    extra l x y - x = (-l) • (y-x) := by
  unfold extra
  module

theorem extra_self {X : Type} [AddCommGroup X] [Module ℝ X] (l : ℝ) (x : X) :
    extra l x x = x := by
  apply sub_eq_zero.mp
  rw [extra_sub,sub_self,smul_zero]

theorem eventually_extra {x y : ℝ} (hx : 0 ≤ x) (hz : x = 0 → y = 0) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 ≤ x - l*(y-x) := by
  rcases hx.eq_or_lt with h|h
  · simp only [hz h.symm,← h,sub_zero,mul_zero,le_refl,eventually_true]
  · have ht : Continuous (fun l : ℝ => x - l*(y-x)) := by fun_prop
    exact ((ht.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (lt_mem_nhds (show 0 < x - 0*(y-x) by simpa using h))).mono fun _ hl => le_of_lt hl

theorem signals_extra (R : Retail) (l : ℝ) (x y : R.Pair L) :
    R.signals (extra l x y) = R.proposed l x y := by
  apply Prod.ext
  · simp only [signals,quantity,order,back,extra,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,proposed]
    ring
  · change R.out _ = R.out x - l • (R.out y - R.out x)
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [R.out_0,front,extra,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        Finset.sum_add_distrib,← Finset.mul_sum,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    | succ j =>
      simp only [Pi.sub_apply,Pi.smul_apply,R.out_succ,extra,Prod.fst_add,Prod.snd_add,
        Prod.smul_fst,Prod.smul_snd,Pi.add_apply,smul_eq_mul]
      ring

namespace GridRun
variable (G : R.GridRun h C J u v)
include G

theorem extra_capped (k : ℕ) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), R.Capped (extra l (u k).1 (v k).1).1 (extra l (u k).1 (v k).1).2 := by
  have hq : 0 ≤ R.quantity (u k).1 := sub_nonneg.mpr (G.reference.allowed k).1.1.2
  have ha : ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 ≤ (R.proposed l (u k).1 (v k).1).2 :=
    eventually_all.mpr fun i => eventually_extra
      (R.out_nonneg (x := (u k).1) (G.reference.allowed k).1 i) ((G.split k).preserves i)
  filter_upwards [ha,eventually_extra hq (G.q_zero k)] with l ho hp
  have he := R.signals_extra l (u k).1 (v k).1
  apply R.capped_out
  · rw [show R.out _ = _ from congrArg Prod.snd he]
    exact ho
  · apply sub_nonneg.mp
    change 0 ≤ (R.signals (extra l (u k).1 (v k).1)).1
    rw [he]
    exact hp

theorem extra_state (k : ℕ) : ∀ᶠ l in 𝓝[>] (0 : ℝ),
    R.perturbedState l u v k = extra l (u k).1.1 (v k).1.1 := by
  induction k with
  | zero => simp only [perturbedState,G.start,extra_self,eventually_true]
  | succ k ih =>
    filter_upwards [ih,G.extra_capped k] with l he ha
    rw [perturbedState,he,← R.signals_extra,G.left,G.right]
    erw [R.repair_same ha]
    exact R.mix_next _ _ _ _ (by ring) _

theorem extra_pair (k : ℕ) : ∀ᶠ l in 𝓝[>] (0 : ℝ),
    (R.perturbed l u v k).1 = extra l (u k).1 (v k).1 := by
  filter_upwards [G.extra_state k,G.extra_capped k] with l he ha
  simp only [perturbed,he,← R.signals_extra]
  exact Prod.ext rfl (R.repair_same ha)

theorem direction (n : ℕ) : ∀ᶠ l in 𝓝[>] (0 : ℝ), R.ExactDirection u v n l := by
  have H : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range n,
      (R.perturbed l u v k).1 = extra l (u k).1 (v k).1 :=
    (Finset.eventually_all _).mpr fun k _ => G.extra_pair k
  filter_upwards [H,G.extra_state n] with l hh hn
  constructor
  · intro k hk
    rw [hh k (Finset.mem_range.mpr hk)]
    have hp := R.signals_extra l (u k).1 (v k).1
    refine ⟨hp,?_,?_⟩
    · rw [show R.out _ = _ from congrArg Prod.snd hp]
      simp only [proposed,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,R.diff_at,R.pack_zero]
      ring
    · rw [R.diff_at,R.ships_pack]
      exact extra_sub l _ _
  · intro j
    change (R.perturbedState l u v n).2 j - _ = _
    rw [hn,← G.pipe]
    exact congrFun (extra_sub l (u n).1.1.2 (v n).1.1.2) j

end GridRun
end OWMR.Retail
