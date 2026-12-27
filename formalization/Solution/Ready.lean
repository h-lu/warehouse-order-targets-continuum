module

public import Solution.ResetWord

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

theorem reset_proof : R.resetGoal := by
  intro L hi I hI hT g V P M S K B H hB
  obtain ⟨lo,up,ρ,hr⟩ := R.inside_exists
  obtain ⟨r,h₁,h₂⟩ := Metric.eventually_nhds_iff.mp (H.margins hi hI hT hB hr.pos)
  have h₃ := sub_pos.mpr hr.top
  let δ₀ := min r (min ((∑ i, lo i)/3) ((R.total-R.d-(∑ i, up i))/3))
  refine ⟨δ₀,lt_min h₁ (lt_min (by have := hr.lower; positivity) (by positivity)),?_⟩
  rintro δ ⟨hd,hd'⟩
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp hd'
  obtain ⟨h₆,h₇⟩ := lt_min_iff.mp h₅
  have hm := h₂ (show dist δ 0 < r by rwa [Real.dist_eq,sub_zero,abs_of_pos hd])
  have hlow : 3*δ < ∑ i, lo i := by linarith
  have hhigh : (∑ i, up i) + 3*δ < R.total - R.d := by linarith
  have hbound : δ < R.total - R.d := by
    have he : (∑ i, lo i) ≤ ∑ i, up i := Finset.sum_le_sum fun i _ => (hr.side i).2.1.le
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((R.d + 2*δ)/(2*δ))
  have hstep := ((div_lt_iff₀ (by positivity)).mp hk).le
  have hup := ((R.limiting_proof L hi I hI hT g V P M S K B H hB).1 δ hd).eventually
  apply hi.around
  filter_upwards [hup,Metric.ball_mem_nhds (R.threshold L) hd] with h hh hb
  have ht : |h - R.threshold L| < δ := by rwa [← Real.dist_eq]
  obtain ⟨f,hf⟩ := (H h hh.1).1.1.2.1.2
  let C : R.Control L := ⟨g h,V h,f,P,M,S,K,B,δ,lo,up,ρ,k+(L:ℕ)⟩
  have hp : R.Prepared h C := ⟨hI.rate hh.1,(H h hh.1).1,(H h hh.1).2,hf,hB⟩
  have hn : R.NearOrders h C := ⟨hp,hd,hbound,hh.2⟩
  have ha : R.InteriorActions h C := ⟨hn,δ,hd,fun s hs a ho i => (hm i h hh.1 ht s hs a ho).1⟩
  have hw : R.ResetData h C := ⟨hr,hlow,hhigh,ha,fun s hs hs' i =>
    (hm i h hh.1 ht s hs (C.f s) (hp.opt hs.1.1)).2 hs'⟩
  exact ⟨hh.1,C,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hp,ha.actions,hw.reset hstep rfl⟩

theorem Interior.interval {R : Retail} (H : R.Interior L) :
    ∃ I, R.RateRange I ∧ R.threshold L ∈ interior I := by
  obtain ⟨l,hl,hl'⟩ := exists_between H.rate.1
  obtain ⟨u,hu,hu'⟩ := exists_between H.1
  exact ⟨Icc l u,.inr ⟨l,u,hl,(hl'.trans hu).le,hu',rfl⟩,by
    rw [interior_Icc]; exact ⟨hl',hu⟩⟩

theorem ready_proof : R.readyGoal := by
  intro L H
  obtain ⟨I,hI,hT⟩ := H.interval
  obtain ⟨g,V,P,M,S,K,h⟩ := R.value_proof.2 _ _ hI
  obtain ⟨B,hB⟩ := exists_gt (max (M (P + R.LA L)) (P + R.LA L) + R.total)
  obtain ⟨d,hd,he⟩ := R.reset_proof L H I hI hT g V P M S K B h hB
  obtain ⟨δ,hδ⟩ := nonempty_Ioo.mpr hd
  apply H.around
  filter_upwards [(he δ hδ).eventually] with x hx
  obtain ⟨C,_,_,_,_,_,_,_,_,hr⟩ := hx.2
  exact ⟨C,hr⟩

end OWMR.Retail
