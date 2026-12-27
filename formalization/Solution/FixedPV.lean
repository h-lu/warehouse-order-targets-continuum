module

public import Solution.FixedIter

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {a h β : ℝ}

def fixedPV (R : Retail) (h a β : ℝ) (s : R.State L) := ⨆ n, R.fixedIter h a β n s

structure FixedParams (R : Retail) (L : ℕ+) (h a β : ℝ) : Prop where
  rate : h ∈ R.rates
  coord : a ∈ Ioo (-R.LA L) 0
  discount : β ∈ Ico 0 1

namespace FixedParams

variable (H : R.FixedParams L h a β)
include H

theorem bound (hs : s ∈ R.fixedSet L a) : R.fixedPV h a β s ≤ R.trialGain L / (1-β) :=
  ciSup_le fun n => R.fixed_iter_bound H.rate H.coord H.discount n hs

theorem bdd (hs : s ∈ R.fixedSet L a) : BddAbove (range fun n => R.fixedIter h a β n s) := by
  refine ⟨R.trialGain L / (1-β),?_⟩
  rintro _ ⟨n,rfl⟩
  exact R.fixed_iter_bound H.rate H.coord H.discount n hs

theorem iter_le (n : ℕ) (hs : s ∈ R.fixedSet L a) :
    R.fixedIter h a β n s ≤ R.fixedPV h a β s := le_ciSup (H.bdd hs) n

theorem nonneg (hs : s ∈ R.fixedSet L a) : 0 ≤ R.fixedPV h a β s := H.iter_le 0 hs

theorem limit (hs : s ∈ R.fixedSet L a) :
    Tendsto (fun n => R.fixedIter h a β n s) atTop (𝓝 (R.fixedPV h a β s)) :=
  tendsto_atTop_ciSup (R.fixed_iter_mono H.rate H.coord H.discount.1 hs) (H.bdd hs)

theorem error (n : ℕ) (hs : s ∈ R.fixedSet L a) :
    R.fixedPV h a β s ≤ R.fixedIter h a β n s + β^n * (R.trialGain L / (1-β)) := by
  let M := R.trialGain L / (1-β)
  have h₁ (j : ℕ) : R.fixedIter h a β (n+j) s ≤ R.fixedIter h a β n s + β^n * M := by
    induction n generalizing s with
    | zero =>
      simpa only [pow_zero,one_mul,Nat.zero_add,fixedIter,Pi.zero_apply,zero_add] using
        R.fixed_iter_bound H.rate H.coord H.discount j hs
    | succ n ih =>
      rw [Nat.succ_add,pow_succ',mul_assoc]
      exact (R.fixed_iter_step h β H.coord (n+j)).compare (R.fixed_iter_step _ _ H.coord n)
        H.coord.2.le H.discount.1 (fun _ => ih) hs
  exact le_of_tendsto ((H.limit hs).comp (tendsto_add_atTop_nat n))
    (Eventually.of_forall fun j => by simpa only [Function.comp_apply,Nat.add_comm j] using h₁ j)

theorem small :
    Tendsto (fun n : ℕ => β^n * (R.trialGain L / (1-β))) atTop (𝓝 0) := by
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one H.discount.1
    H.discount.2).mul_const (R.trialGain L / (1-β))

theorem uniform : TendstoUniformlyOn (R.fixedIter h a β) (R.fixedPV h a β)
    atTop (R.fixedSet L a) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [H.small.eventually (gt_mem_nhds hε)] with n hn s hs
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (H.iter_le n hs))]
  exact (sub_le_iff_le_add'.mpr (H.error n hs)).trans_lt hn

theorem cont : ContinuousOn (R.fixedPV h a β) (R.fixedSet L a) :=
  H.uniform.continuousOn (Frequently.of_forall fun _ => R.fixed_cont _ _ H.coord.2.le _)

theorem convex : ConvexOn ℝ (R.fixedSet L a) (R.fixedPV h a β) := by
  refine ⟨R.fixed_convex _ _,?_⟩
  intro s hs t ht u v hu hv he
  exact le_of_tendsto_of_tendsto
    (H.limit ((R.fixed_convex _ _) hs ht hu hv he))
    (((H.limit hs).const_mul u).add ((H.limit ht).const_mul v))
    (Eventually.of_forall fun n => (R.fixed_iter_convex h H.coord H.discount.1 n).2 hs ht hu hv he)

theorem trim (hs : s ∈ R.fixedSet L a) (ht : t ∈ R.fixedSet L a)
    (he : t.2 = s.2) (hr : ∀ i, min (s.1 i) (R.LA L) ≤ t.1 i) :
    R.fixedPV h a β t ≤ R.fixedPV h a β s :=
  le_of_tendsto_of_tendsto (H.limit ht) (H.limit hs) (Eventually.of_forall fun n =>
    R.fixed_trim H.rate H.coord H.discount.1 n hs ht he hr)

end FixedParams
end OWMR.Retail
