module

public import Solution.DirectionalLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem linear_proof (R : Retail) : R.linearGoal := by
  intro L h C H
  obtain ⟨K,hK,hrev⟩ := R.reverse_proof L h C H
  refine ⟨K,hK,fun n hn J hj s hs => ?_⟩
  intro cost err
  let u := C.trajectory s
  let v := C.rounded J s
  let w := fun l D => R.perturbed l (u D) (v D)
  let F := fun l D => R.pathSum h (w l D) n - R.pathSum h (u D) n
  let G := fun l D => R.terminalBound (u D) (w l D) n
  obtain ⟨B,_,hb⟩ := C.uniform_perturb h J n
  have hu : Measurable u := H.reference_adapted.process _
  have hw (l : ℝ) : Measurable (w l) :=
    (H.reference_adapted.perturb (H.grid_adapted hj) l).process _
  have hm (l : ℝ) : Measurable (F l) :=
    ((R.measurable_pathSum h n).comp (hw l)).sub ((R.measurable_pathSum h n).comp hu)
  have hm' (l : ℝ) : Measurable (G l) := by
    have he := (R.measurable_terminalBound n).comp (hu.prodMk (hw l))
    exact he
  have he (D) (hd : R.InBox D) (l) (hl : l ∈ Ioc (0 : ℝ) 1) :
      R.terminalDistance (u D) (w l D) n ≤ G l D ∧ G l D + |F l D| ≤ B * l :=
    by
      have H₁ : R.GridRun h C J (u D) (v D) := H.grid_run hj hs hd
      have P : R.Possible s (w l D) := perturbed_possible (u := u D) hs.1.1.1 (v D) l
      exact ⟨P.terminal_le (u := u D) H₁.reference (fun _ => rfl) hn,
        (hb (u D) (v D) H₁ l hl.1.le).2⟩
  refine directional_limit (f := cost) (g := err) hm hm' (B := B) ?_
    (fun D hd => (H.grid_run hj hs hd).derivative n) (fun D hd => (H.grid_run hj hs hd).terminal_limit hn) ?_
  · intro D hd l hl
    have h₁ : 0 ≤ G l D := R.terminal_nn (u D) (w l D) n
    rw [abs_of_nonneg h₁]
    have h₂ := (he D hd l hl).2
    exact ⟨(le_add_of_nonneg_left h₁).trans h₂,(le_add_of_nonneg_right (abs_nonneg _)).trans h₂⟩
  · filter_upwards [hrev J hj n hn s hs,Ioc_mem_nhdsGT zero_lt_one] with l hl hp
    let change := fun D => C.V (R.clippedState (w l D) n) - C.V (C.walk s D n)
    refine ⟨fun D => F l D + change D,hl.1,hl.2.1,fun D hd => ?_⟩
    exact add_le_add_right ((le_abs_self (change D)).trans ((hl.2.2 D hd).trans
      (mul_le_mul_of_nonneg_left (he D hd l hp).1 hK.le))) (F l D)

end OWMR.Retail
