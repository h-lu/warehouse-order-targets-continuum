module

public import Solution.SumDensity
public import Solution.Transition

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) (i : Fin R.n)

def priorSum (w : Fin (R.lead i : ℕ) → R.Vec) := ∑ t, w t i

def priorLaw := (R.words (R.lead i)).map (R.priorSum i)

instance priorLaw_prob : IsProbabilityMeasure (R.priorLaw i) := by
  unfold priorLaw priorSum
  infer_instance

instance priorLaw_null : NullSingletonClass (R.priorLaw i) := by
  constructor
  intro y
  unfold priorLaw priorSum
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (R.lead i).pos.ne'
  rw [hj]
  apply sum_null (fun _ : Fin (j+1) => R.day) (fun _ x => x i)
    (fun _ => measurable_pi_apply i) _ y
  intro x
  exact Measure.pi_eval_preimage_null (fun k => (R.demand k : Measure ℝ)) (i := i)
    (measure_singleton x)

theorem prior_support :
    (R.priorLaw i).support = Icc 0 (((R.lead i : ℕ) : ℝ) * R.A i) := by
  let j := (R.lead i : ℕ)
  have hs := support_increasing ((R.words_support j).trans (R.wordBox_eq j))
    (fun _ => R.A_nonneg) (R.wordBox_eq j ▸ R.wordBox_connected j)
    (show Continuous (fun w : Fin j → R.Vec => ∑ t, w t i) by fun_prop)
    (fun _ _ h => Finset.sum_le_sum fun t _ => h t i)
  simpa [j] using! hs

theorem retail_product :
    R.retailLaw i = ((R.priorLaw i).prod (R.demand i)).map (fun q => q.1 + q.2) := by
  let n := (R.lead i : ℕ)
  have hs : MeasurePreserving Prod.swap (R.day.prod (R.words n)) ((R.words n).prod R.day) :=
    ⟨by fun_prop,Measure.prod_swap⟩
  have he := hs.comp (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n+1) => R.Vec) (fun _ => R.day) 0)
  have hm : MeasurePreserving (R.priorSum i) (R.words n) (R.priorLaw i) :=
    ⟨by unfold priorSum; fun_prop,rfl⟩
  have ht : MeasurePreserving (fun x => x i) R.day (R.demand i) :=
    measurePreserving_eval (fun k => (R.demand k : Measure ℝ)) i
  have hp := (hm.prod ht).comp he
  rw [← hp.map_eq,Measure.map_map (by fun_prop) hp.measurable]
  apply Measure.map_congr
  apply Eventually.of_forall
  intro w
  change (∑ t, w t i) = (∑ t : Fin n, w ((0 : Fin (n+1)).succAbove t) i) + w 0 i
  rw [Fin.sum_univ_succ,add_comm]
  simp
  rfl

theorem ClosedDensities.retail {R : Retail} (H : R.ClosedDensities) (i : Fin R.n) :
    ∃ K f, 0 < K ∧ DensityOn (R.retailLaw i) univ f ∧ Continuous f ∧
      (∀ x, f x ∈ Icc 0 K) ∧ ∀ x ∈ Ioo 0 (R.endpoint i), 0 < f x := by
  obtain ⟨K,p,B⟩ := H.box_pdf i
  have hc := B.sum_cont (R.priorLaw i)
  have hn := B.bounds (R.priorLaw i)
  refine ⟨K,_,B.bound,⟨hc.measurable.indicator MeasurableSet.univ,fun x _ => (hn x).1,?_⟩,
    hc,hn,fun x hx => ?_⟩
  · rw [Measure.restrict_univ,Measure.restrict_univ,R.retail_product,B.sum_density]
  have ha := (R.positive i).1
  exact B.sum_pos _ ha (mul_pos (Nat.cast_pos.mpr (R.lead i).pos) ha) (R.prior_support i)
    (by simpa only [endpoint,add_mul,one_mul,add_comm] using hx)

end OWMR.Retail
