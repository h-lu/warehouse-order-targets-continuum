module

public import Solution.TargetInterval

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L} {W : R.WordData C}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)} {t : ℕ}
  {w : Fin (C.m+W.k) → R.Vec}

theorem Varying.interval_len (A : R.Varying W) (h : ℝ) : R.U h - W.b < R.U h - W.a :=
  sub_lt_sub_left A.strict _

theorem strictList_proof (R : Retail) : R.strictListGoal := by
  intro L h C μ H hu W A J hJ ξ hξ
  obtain ⟨hb,ν,S,hν,hl,_,_,hs⟩ := R.listOccupation_proof L h H.prep.rate J hJ ξ hξ
  refine ⟨lt_of_not_ge (fun he => ?_),hb.trans_lt ENNReal.ofReal_lt_top⟩
  have hv : R.Minimizes h ν :=
    ⟨hν,fun _ h' => hl.trans (he.trans (H.prep.verified.2.2.2.2.2 _ h').1)⟩
  rw [hu.2.2.1 _ hv] at hs
  have hi := (R.interval_proof _ _ _ _ H hu W A).2.1
  exact (S.finite_toSet.image _).not_infinite
    ((Icc_infinite (A.interval_len h)).mono (hi.trans hs))

theorem Ready.right_conclusions (H : R.Ready h C) (hu : R.UniqueLaw h C μ)
    (A : R.Varying W) : R.RightConclusions h C.c μ :=
  ⟨H.prep.verified.1,hu.1,hu.2.2.1,hu.2.1,(H.unique_law hu.1).2,
    ⟨_,_,A.interval_len h,(R.interval_proof L h C μ H hu W A).2.1⟩,
    R.strictList_proof L h C μ H hu W A⟩

theorem transitionWitness_proof (R : Retail) : R.transitionWitnessGoal := by
  intro L I
  apply I.right
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (R.ready_proof L I).eventually,
    (R.nonconstant_proof L I).eventually] with h hh hn
  obtain ⟨C,H⟩ := hh
  obtain ⟨μ,hu,_⟩ := R.uniqueness_proof L h C H
  obtain ⟨W,A⟩ := R.word_proof L h C H hn
  exact ⟨C,μ,W,H,hu,A,H.right_conclusions hu A⟩

end OWMR.Retail

namespace OWMR.Tasks

theorem words_proof (R : Retail) : words R :=
  ⟨R.segment_proof,R.word_proof,R.interval_proof,R.strictList_proof,R.transitionWitness_proof⟩

end OWMR.Tasks
