module

public import Solution.LowHistory

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem strictHistory_proof (R : Retail) : R.strictHistoryGoal := by
  intro L h r e H he
  dsimp only
  intro c V f t l G F S T U s hs u hu hx
  have P : R.CapProblem h r e c V t l := ⟨H,G,S,T⟩
  have hu' := interior_subset hu
  obtain ⟨i,hi,_⟩ := R.min_index R.A
  have hwi : R.A i = R.d := hi.symm
  obtain ⟨B,hB,hM⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (P.near_missing he U i hwi)
  obtain ⟨O,hO,ho,hw⟩ := mem_nhds_iff.mp hB
  have hsupp : R.missingWord L i ∈ (R.words L).support := by
    rw [R.words_support]; exact R.missing_mem _ _
  have hp := (Measure.mem_support_iff_forall _).mp hsupp _ (ho.mem_nhds hw)
  refine ⟨i,O,hwi,ho,hp,hw,?_⟩
  let a := R.edge L + e
  let y := R.atReceipt a f s u
  filter_upwards [R.stream_ae,P.smooth f (R.beforeOrder a f s u)] with D hD hd
  intro hn
  let w : Fin L → R.Vec := fun j => D j.val
  have hw' : w ∈ R.wordBox L := fun _ => hD _
  have hdata : (∑ k, t (R.wordTail L a 1 le_rfl w) k) < a + R.X L w ∧ a + R.X L w < r ∧
      t (R.wordTail L a 0 (by decide) w) i + w (lastDate L) i <
        l (R.wordTail L a 1 le_rfl w) (a + R.X L w) i :=
    hM ⟨hO hn,hw'⟩
  have A := (H.endpoint F hs hu' hD).1
  have hb : R.front (y D) = a + R.X L w := R.walk_front _ _ _ _
  have hz : R.tail (y D) = R.wordTail L a 1 le_rfl w := R.receipt_tail _ _ _ _
  rw [← hb,← hz] at hdata
  obtain ⟨ht,hr,hv⟩ := hdata
  have hi' := (P.low_cap F hs hu' hx.2 hD i).trans_lt hv
  have hl := P.positive_slope A.generated ht hr hd
  exact ⟨ht,hr,hi',hl,P.excluded A.generated A.mem.1.2
    ⟨(P.base A.generated le_rfl).total.trans_lt ht,hr⟩ A.slack hd hl (fun hm => hi'.not_ge (hm i))⟩

end OWMR.Retail
