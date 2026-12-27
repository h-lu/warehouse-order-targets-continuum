module

public import Solution.Neutral

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h r e : ℝ}

theorem total_le_LA (L : ℕ+) : R.total ≤ R.LA L :=
  le_mul_of_one_le_left R.total_pos.le (by exact_mod_cast L.pos)

theorem other_store (i : Fin R.n) : ∃ j, j ≠ i := by
  have : Nontrivial (Fin R.n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact R.two)
  exact exists_ne _

theorem small_radius (H : R.Interior L) :
    ∃ r : ℝ, 0 < r ∧ 5*r < R.d ∧ ∀ i, 3*r < R.u i (R.threshold L) := by
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ 5*r < R.d ∧ ∀ i, 3*r < R.u i (R.threshold L) := by
    refine Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
      (Eventually.and ?_ (eventually_all.mpr fun i => ?_)))
    · exact (eventually_lt_nhds (div_pos R.d_pos (show (0:ℝ) < 5 by norm_num))).mono
        fun _ hx => by linarith
    · exact (eventually_lt_nhds (div_pos (R.u_pos i H.rate) (show (0:ℝ) < 3 by norm_num))).mono
        fun _ hx => by linarith
  exact hr.exists

theorem offsetGoal_aux (H : R.Interior L) (hr : 0 < r) (hr' : 5*r < R.d)
    (hu : ∀ i, 3*r < R.u i (R.threshold L)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ R.d + ε < R.total ∧ ∀ᶠ h in 𝓝 (R.threshold L),
      ∀ i, 2*r < R.u i h ∧ ε < R.staticSplit h r i := by
  have hb : R.U (-R.Pmin) < R.U (R.threshold L) - max r 0 := by
    rw [max_eq_left hr.le]; linarith [H.room]
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < r ∧ R.d + ε < R.total ∧
      ∀ i, ε < R.staticSplit (R.threshold L) r i := by
    refine Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds hr).and (Eventually.and ?_ (eventually_all.mpr fun i => ?_))))
    · exact (eventually_lt_nhds (sub_pos.mpr R.d_lt_total)).mono fun _ ht => by linarith
    · exact eventually_lt_nhds (R.static_inside H.rate hr hb i).1
  obtain ⟨ε,hε,hrε,hd,hs⟩ := he.exists
  refine ⟨ε,hε,hrε,hd,eventually_all.mpr fun i => Eventually.and ?_ ?_⟩
  · exact (R.u_at i ⟨H.rate.1,H.1⟩).eventually (lt_mem_nhds (by linarith [hu i]))
  · have ht : ContinuousAt (fun h => R.staticSplit h r i) (R.threshold L) :=
      tendsto_pi_nhds.mp ((R.static_at ⟨H.rate.1,H.1⟩ r).tendsto.comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)) i
    exact ht.eventually (lt_mem_nhds (hs i))

theorem offset_proof : R.offsetGoal := by
  intro L H
  obtain ⟨r,hr,hd,hu⟩ := R.small_radius H
  obtain ⟨ε,hε,h₁,h₂,h₃⟩ := R.offsetGoal_aux H hr hd hu
  obtain ⟨δ,hδ,hs⟩ := R.static_proof L H
  refine ⟨r,min ε δ,lt_min hε hδ,(min_le_left _ _).trans_lt h₁,H.around ?_⟩
  filter_upwards [h₃,hs.eventually,H.near] with h hh hb hh' e he
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he.2
  have hn := he.1
  have ha : h ∈ R.rates := ⟨hh'.1,hh'.2.le⟩
  refine ⟨ha,hr,hd,fun i => ⟨hu i,(hh i).1⟩,⟨hn,he₁.trans h₁⟩,?_,by linarith,?_⟩
  · unfold edge
    change -R.LA L < R.d - R.LA L + e ∧ R.d - R.LA L + e < 0
    constructor <;> linarith [R.d_pos,R.total_le_LA L]
  intro b hb'
  obtain ⟨hm,hv,_,hi,_⟩ := hb.1 b (hb'.2.trans (by linarith))
  refine ⟨hm,hv,fun i => ⟨hi hb'.1 i,fun hbr => ?_⟩⟩
  have hl (j) : e < R.staticSplit h b j :=
    (he₁.trans (hh j).2).trans_le (R.static_mono h j hbr)
  obtain ⟨j,hj⟩ := R.other_store i
  have ht := Finset.add_le_sum (s := Finset.univ) (f := R.staticSplit h b)
    (fun k _ => hm.1 k) (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
  rw [R.split_sum ha hm,max_eq_left hb'.1.le] at ht
  exact ⟨hl i,by linarith [hl j]⟩

end OWMR.Retail
