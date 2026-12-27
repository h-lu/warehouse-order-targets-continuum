module

public import Solution.CopyValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem open_rectangle (lo hi : R.Vec) : IsOpen (R.openBox lo hi) := by
  unfold openBox
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_Ioo.preimage (continuous_apply _)

structure InsideBox (lo hi : R.Vec) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  side : ∀ i, 2*ρ < lo i ∧ lo i < hi i ∧ hi i < R.A i
  top : (∑ i, hi i) < R.total - R.d

theorem inside_exists : ∃ lo hi ρ, R.InsideBox lo hi ρ := by
  have hT := R.total_pos
  have hA := R.d_lt_total
  obtain ⟨r,hr,hb⟩ := exists_between (div_pos (sub_pos.mpr hA)
    (mul_pos (by norm_num : (0:ℝ) < 2) hT))
  have hc := (lt_div_iff₀ (by positivity)).mp hb
  have h : 2*r < 1 := lt_of_mul_lt_mul_right (by nlinarith [R.d_pos]) hT.le
  refine ⟨fun i => r*R.A i,fun i => 2*r*R.A i,r*R.d/3,⟨by have := R.d_pos; positivity,
    fun i => ?_,?_⟩⟩
  · have hi := (R.positive i).1
    exact ⟨by nlinarith [mul_pos hr R.d_pos,mul_le_mul_of_nonneg_left (R.d_le i) hr.le],
      mul_lt_mul_of_pos_right (by linarith) hi,mul_lt_of_lt_one_left hi h⟩
  · rw [← Finset.mul_sum]
    change (2*r)*R.total < _
    linarith

namespace InsideBox

variable {R} {lo hi D : R.Vec} {ρ : ℝ}

theorem lower (H : R.InsideBox lo hi ρ) : 0 < ∑ i, lo i := by
  have := R.index_exists
  exact Finset.sum_pos (fun i _ => (mul_pos (by norm_num) H.pos).trans (H.side i).1)
    Finset.univ_nonempty

theorem sub (H : R.InsideBox lo hi ρ) (hd : D ∈ R.openBox lo hi) : D ∈ R.box :=
  ⟨fun i => (mul_pos (by norm_num) H.pos).le.trans ((H.side i).1.le.trans (hd i).1.le),
    fun i => (hd i).2.le.trans (H.side i).2.2.le⟩

theorem mass (H : R.InsideBox lo hi ρ) : 0 < R.day (R.openBox lo hi) := by
  choose d hd he using fun i => exists_between (H.side i).2.1
  have hm : d ∈ R.openBox lo hi := fun i => ⟨hd i,he i⟩
  have hx : d ∈ R.day.support := by rw [R.day_support]; exact H.sub hm
  exact (Measure.mem_support_iff_forall _).mp hx _ ((R.open_rectangle lo hi).mem_nhds hm)

end InsideBox
end OWMR.Retail
