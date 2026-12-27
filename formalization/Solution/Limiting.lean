module

public import Solution.ClusterAction

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

@[fun_prop] theorem cont_boundaryP : Continuous (R.boundaryP (L := L)) :=
  R.cont_back.min continuous_const

theorem limiting_proof : R.limitingGoal := by
  intro L hi I _hi ht g v P M S K B H hB X
  have hI : I ∈ 𝓝 (R.threshold L) := mem_interior_iff_mem_nhds.mp ht
  have hc := (R.compact_box (H _ (mem_of_mem_nhds hI)).1.2.2.1 hB.radius).1
  constructor
  · intro ε hε
    apply hi.around
    refine Eventually.and hI ?_
    by_contra hf
    have hf' := (not_eventually.mp hf).and_eventually (show ∀ᶠ h in 𝓝 (R.threshold L), h ∈ I from hI)
    obtain ⟨h,hh,hn⟩ := exists_seq_forall_of_frequently hf'
    push Not at hn
    choose s hs a ha hle using fun n => (hn n).1
    obtain ⟨t,_,j,hj,hs'⟩ := hc.tendsto_subseq hs
    obtain ⟨b,k,hk,ha',he,_⟩ := H.action_subseq hi hB (hh.comp hj.tendsto_atTop)
      hs' (b := a ∘ j) fun n => ⟨(hn _).2,hs _,ha _⟩
    have hlim := (ha'.snd_nhds.sub ((R.cont_boundaryP.tendsto t).comp
      (hs'.comp hk.tendsto_atTop))).abs
    rw [he,sub_self,abs_zero] at hlim
    exact hε.not_ge (ge_of_tendsto hlim (Eventually.of_forall fun n => hle _))
  · intro h s a t hn hh hs ht'
    refine subseq_criterion fun j hj => ?_
    obtain ⟨b,k,hk,ha',_,he⟩ := H.action_subseq hi hB (hh.comp hj)
      (hs.comp hj) (b := a ∘ j) fun n => hn _
    exact ⟨k,hk.tendsto_atTop,(he ht') ▸ ha'.fst_nhds⟩

end OWMR.Retail
