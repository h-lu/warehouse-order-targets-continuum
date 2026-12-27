module

public import Solution.InterpBound

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

  {s : R.State L} {x y : ℝ} {n j : ℕ} {D : ℕ → R.Vec}
  {r K : ℝ} {f : ℝ → ℝ}

theorem Test.word_int (T : R.Test C f) (A : R.Varying W) (H : R.Ready h C) :
    ContinuousOn (fun w => f (W.P w)^2) W.rect :=
  (T.1.comp' A.cont fun _ hw => A.p_mem H hw).pow 2

theorem Test.event_integral (T : R.Test C f) (A : R.Varying W) (H : R.Ready h C)
    (hu : R.Minimizes h μ) (hq : R.Stationary μ Q) (ht : C.m+W.k ≤ t) :
    IntegrableOn (fun u : R.Process L => f (u t).1.2.2 ^ 2) (W.event t) Q ∧
    (∫ u in W.event t, f (u t).1.2.2 ^ 2 ∂Q) =
      ∫ w in W.rect, f (W.P w)^2 ∂R.words (C.m+W.k) := by
  let n := C.m+W.k
  have hm : MeasurePreserving (R.window n (t-n)) (Q.restrict (W.event t))
      ((R.words n).restrict W.rect) :=
    (hq.1.window_law n (t-n)).restrict_preimage W.rect_closed.measurableSet
  have hi : Integrable (fun w => f (W.P w)^2) ((R.words n).restrict W.rect) :=
    (T.word_int A H).integrableOn_compact isCompact_Icc
  have he : (fun u => f (W.P (R.window n (t-n) u))^2) =ᵐ[Q.restrict (W.event t)]
      (fun u => f (u t).1.2.2^2) := by
    filter_upwards [ae_restrict_of_ae (A.event H hu hq ht).2,ae_restrict_mem (W.event_meas t)]
      with u hg hw
    rw [(hg hw).2.2]
  exact ⟨((hm.integrable_comp hi.aestronglyMeasurable).mpr hi).congr he,
    (integral_congr_ae he.symm).trans (pull_mean hm hi)⟩

theorem mass_proof (R : Retail) : R.massGoal := by
  intro hd L h C μ H hu W A
  obtain ⟨K,d,hk,hp,hμ,he,_⟩ := R.energy_proof hd L h C H W A
  obtain ⟨c,hc,ht⟩ := R.interpolation_proof L h C H W A ⟨K,hk,fun n hn => (he n hn).2⟩
  refine ⟨d*c,mul_pos hp hc,fun Q hq f T t hn => ?_⟩
  obtain ⟨hi,hg⟩ := T.event_integral A H hu.1 hq hn
  refine ⟨hi,?_⟩
  rw [hg,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (ht _ T).2 hp.le).trans
    (W.weighted hp hμ (T.word_int A H) (fun _ _ => sq_nonneg _))

end OWMR.Retail
