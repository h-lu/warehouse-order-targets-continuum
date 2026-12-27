module

public import Solution.HighSlack

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e c x y : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {D v w : R.Vec} {i : Fin R.n} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}

theorem FixedValue.uncapped_eq (G : R.FixedValue h a c V)
    (P : R.OpenSplit h a V (R.tail (R.fixedNext a ζ 0 D)) (R.front (R.fixedNext a ζ 0 D)) w)
    (hs : R.fixedNext a ζ v D ∈ R.fixedSet L a) (hw : w ≤ v+D) :
    V (R.fixedNext a ζ v D) =
      R.objective h V (R.fixedNext a ζ 0 D) (w,a) - c := by
  have hm := P.constrained G hs rfl rfl hw
  have ht := hm.2
  rw [R.fixed_objective] at ht
  rw [R.fixed_objective]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ht)

theorem one_distance (R : Retail) (a e : ℝ) (ζ : Tail L) (i : Fin R.n) (x y : ℝ) (D : R.Vec) :
    ‖R.fixedNext a ζ (R.atOne e i x) D - R.fixedNext a ζ (R.atOne e i y) D‖ ≤ |x-y| := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Prod.fst_sub,R.fixedNext_fst,R.fixedNext_fst,add_sub_add_right_eq_sub]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    rcases eq_or_ne j i with rfl|hj
    · simp
    · simp [hj]
  · rw [Prod.snd_sub,R.fixedNext_snd _ _ _ (R.atOne e i y),sub_self,norm_zero]
    exact abs_nonneg _

theorem CapProblem.locally_constant (H : R.CapProblem h r e c V t l) (hd : R.InteriorDay D)
    (i : Fin R.n) (hbad : R.benchmark L h (R.edge L + e) e l i ≤ t (R.highTail L (R.edge L + e)) i) :
    let a := R.edge L + e
    let Z := R.highTail L a
    ∀ᶠ x in 𝓝 (t Z i), 0 ≤ x → V (R.fixedNext a Z (R.atOne e i x) D) =
      V (R.fixedNext a Z (R.atOne e i (t Z i)) D) := by
  intro a Z
  have hz : Z ∈ R.generated L a := R.high_generated _ _
  obtain ⟨w,P,hi,hj⟩ := H.slack_one hd i hbad
  have h₁ : w i - D i < t Z i := sub_lt_iff_lt_add.mpr hi
  have h₂ (x) (hx : 0 ≤ x) (hk : w i - D i < x) :
      V (R.fixedNext a Z (R.atOne e i x) D) = R.objective h V (R.fixedNext a Z 0 D) (w,a) - c := by
    apply H.value.uncapped_eq P (H.offset.successor hz
      (R.one_nonneg H.offset.nonneg _ hx) hd.mem)
    intro j
    rw [Pi.add_apply]
    rcases eq_or_ne j i with rfl|hne
    · rw [R.atOne_self]; exact (sub_lt_iff_lt_add.mp hk).le
    · rw [R.atOne_other hne]; exact hj _
  filter_upwards [eventually_gt_nhds h₁] with x hk hx
  exact (h₂ x hx hk).trans (h₂ _ (H.min hz i).1.1 h₁).symm

end OWMR.Retail
