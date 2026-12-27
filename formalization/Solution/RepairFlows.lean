module

public import Solution.SecondMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {s : R.State L} {a : R.Action} {x y : R.Pair L}
  {u v : R.Out} {p e ρ : ℝ}

/-- A continuous expression for the outflows used in the repair. -/
def trimFlows (u : R.Out) (p : ℝ) : R.Out :=
  u - R.fill u ((∑ i, u i) - p) + R.pack (max (p - ∑ i, u i) 0) 0

theorem fill_nonpos (hu : 0 ≤ u) (hp : p ≤ 0) : R.fill u p = 0 := by
  funext i
  rw [fill,max_eq_right (sub_nonpos.mpr (hp.trans (Finset.sum_nonneg fun j _ => hu j))),
    min_eq_right (show 0 ≤ u i from hu i)]
  rfl

theorem repair_formula (s : R.State L) (a : ℝ × R.Out) :
    R.repair s a =
      (s.1 - R.ships (R.trimFlows (fun i => max (a.2 i) 0) (R.onHand s)), R.back s - max a.1 0) := by
  unfold repair trimFlows
  dsimp only
  let u : R.Out := fun i => max (a.2 i) 0
  have hu : 0 ≤ u := fun _ => le_max_right _ _
  congr 3
  split
  next h =>
    rw [max_eq_right (sub_nonpos.mpr (sub_nonneg.mp h))]
    have he : R.pack 0 0 = 0 := R.out_ext rfl (by rw [ships_pack]; rfl)
    rw [he,add_zero]
  next h =>
    rw [R.fill_nonpos hu (le_of_not_ge h),sub_zero,
      max_eq_left (sub_nonneg.mpr (le_of_lt (sub_neg.mp (lt_of_not_ge h))))]
    ext i
    cases i using Fin.cases with
    | zero => simp only [Function.update_self,Pi.add_apply,R.pack_zero]; ring
    | succ j => simp

theorem trim_valid (hu : 0 ≤ u) (hp : 0 ≤ p) :
    0 ≤ R.trimFlows u p ∧ (∑ i, R.trimFlows u p i) = p := by
  constructor
  · apply add_nonneg (sub_nonneg.mpr (takeUp_range hu _).2)
    intro j
    cases j using Fin.cases with
    | zero => exact le_max_right _ _
    | succ i => simp
  · simp only [trimFlows,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [R.sum_out (R.pack _ _),R.pack_zero,R.ships_pack]
    simp only [Pi.zero_apply,Finset.sum_const_zero,add_zero]
    rcases le_total p (∑ i, u i) with h|h
    · rw [show R.fill u = takeUp u from rfl,max_eq_right (sub_nonpos.mpr h),takeUp_sum hu (sub_nonneg.mpr h)
        (sub_le_self _ hp)]
      ring
    · rw [R.fill_nonpos hu (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      simp

theorem repair_capped (hs : R.PhysicalState s) (a : ℝ × R.Out) : R.Capped s (R.repair s a) := by
  rw [R.repair_formula]
  obtain ⟨hu,he⟩ := R.trim_valid (u := fun i => max (a.2 i) 0) (fun i => le_max_right _ _)
    (R.onHand_nonneg hs)
  exact R.flows_capped hu he (sub_le_self _ (le_max_right _ _))

def signals (x : R.Pair L) : ℝ × R.Out := (R.quantity x,R.out x)

theorem repair_same (hx : R.Capped x.1 x.2) : R.repair x.1 (R.signals x) = x.2 := by
  have hu : (fun i => max (R.out x i) 0) = R.out x :=
    funext fun i => max_eq_left (R.out_nonneg hx i)
  simp only [repair,signals,hu,R.out_sum,sub_self,le_refl,ite_true,
    R.fill_nonpos (R.out_nonneg hx) le_rfl,sub_zero,R.ships_out,sub_sub_cancel,
    max_eq_left (show 0 ≤ R.back x.1 - x.2.2 from sub_nonneg.mpr hx.1.2),quantity,order]

end OWMR.Retail
