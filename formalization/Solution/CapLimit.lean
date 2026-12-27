module

public import Solution.ByCaps

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c : ℝ} {V : R.State L → ℝ}

namespace SmallOffset
variable (H : R.SmallOffset L h r e)
include H

theorem caps_limit {F : ℕ → R.State L → ℝ} (hf : ∀ n, R.ByCaps (R.edge L + e) e (F n))
    (hc : ∀ n, ContinuousOn (F n) (R.fixedSet L (R.edge L + e)))
    (hv : ContinuousOn V (R.fixedSet L (R.edge L + e)))
    (ht : OnBounds (R.fixedSet L (R.edge L + e)) F V) : R.ByCaps (R.edge L + e) e V := by
  refine ByCaps.limit H.nonneg hf ?_
  intro ζ hζ v hv'
  let q : R.Pair L := (R.assemble 0 0 ζ,v,R.edge L + e)
  exact R.next_limit (R.fixed_closed L _) ht hc hv (x := fun _ => q) (q := q)
    (fun _ => H.successor hζ hv') (fun _ _ => H.successor hζ hv') tendsto_const_nhds

theorem discounted_caps {β : ℝ} (G : R.FixedParams L h (R.edge L + e) β) :
    R.ByCaps (R.edge L + e) e (R.fixedPV (L := L) h (R.edge L + e) β) := by
  refine H.caps_limit (fun n => (H.iter_caps G.discount.1 n).toByCaps)
    (R.fixed_cont _ _ H.coord.2.le) G.cont ?_
  intro B ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp G.uniform ε hε] with n hn x hx _
  rw [← Real.dist_eq,dist_comm]
  exact hn x hx

theorem center_caps (S : R.ByCaps (R.edge L + e) e V)
    (hc : ContinuousOn V (R.fixedSet L (R.edge L + e))) (m : ℝ) :
    R.ByCaps (R.edge L + e) e (fun x => V x - m) := by
  have he (ζ) (hζ : ζ ∈ R.generated L (R.edge L + e)) (v) (hv : 0 ≤ v) :
      R.continuation (R.edge L + e) (fun x => V x - m) ζ v =
        R.continuation (R.edge L + e) V ζ v + -m := by
    rw [continuation,continuation,integral_sub (H.expectation_int hc hζ hv) (integrable_const _),
      integral_const,probReal_univ,one_smul,sub_eq_add_neg]
  refine ⟨fun ζ hζ => (S.form _ hζ).under H.nonneg ⟨_,he _ hζ⟩,fun ζ hz i x hx => ?_⟩
  rw [he _ hz.generated _ (R.one_nonneg H.nonneg _ hx),he _ hz.generated _ (R.all_nonneg H.nonneg),
    S.dormant _ hz _ _ hx]

theorem detailed (G : R.FixedValue h (R.edge L + e) c V) :
    R.Detailed (R.edge L + e) e V := by
  obtain ⟨β,P⟩ := G.1.recover H.rate H.coord
  exact ⟨G.shape H.rate H.coord,H.caps_limit
    (fun n => H.center_caps (H.discounted_caps (P.params n)) (P.params n).cont
      (R.fixedInf L h (R.edge L + e) (β n)))
    (fun n => (P.params n).cont.sub continuousOn_const) G.cont P.uniform⟩

end SmallOffset
end OWMR.Retail
