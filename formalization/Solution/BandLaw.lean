module

public import Solution.Coalescence

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {μ : Measure (R.Pair L)} {Q : Measure (R.Process L)}

theorem Prepared.best_law (H : R.Prepared h C) :
    ∃ μ : Measure (R.Pair L), R.Minimizes h μ ∧ R.lawCost h μ = ENNReal.ofReal C.c := by
  obtain ⟨μ,hu,he⟩ := H.verified.2.2.2.2.1
  exact ⟨μ,⟨hu,fun ν hv =>
    he.trans_le (H.verified.2.2.2.2.2 ν hv).1⟩,he⟩

theorem Prepared.min_cost (H : R.Prepared h C) (hu : R.Minimizes h μ) :
    R.lawCost h μ = ENNReal.ofReal C.c := by
  obtain ⟨ν,hv,he⟩ := H.best_law
  exact le_antisymm ((hu.2 _ hv.1).trans_eq he) (H.verified.2.2.2.2.2 _ hu.1).1

theorem Prepared.support (H : R.Prepared h C) (hu : R.Minimizes h μ) :
    μ.fst.support ⊆ C.X :=
  (R.compactStates_proof L h H.rate _ _ _ _ _ _ _ H.eqn H.large).2.2.2.2 _ hu.1 (H.min_cost hu)

theorem Ready.band_support (H : R.Ready h C) (hu : R.Minimizes h μ) :
    μ.fst.support ⊆ C.bandSet := by
  obtain ⟨Q,_,_,_,hq,_⟩ := (R.stationary_proof _ _ hu.1.1).1
  have hm := R.stationary_optimal H.prep.eqn.1 H.prep.rate H.prep.eqn.2.1 hu.1 (H.prep.min_cost hu) hq
  have hx : ∀ᵐ q ∂μ, q.1 ∈ C.X :=
    ae_of_ae_map measurable_fst.aemeasurable
      ((show ∀ᵐ s ∂μ.fst, s ∈ μ.fst.support from Measure.support_mem_ae).mono fun _ hs =>
        H.prep.support hu hs)
  rw [← hq.2.1 0] at hx
  apply R.stationary_subset hq H.prep.bandCompact.isClosed
  filter_upwards [hm,ae_of_ae_map (measurable_pi_apply 0).fst.aemeasurable hx] with u hu hs
  exact eventually_atTop.mpr ⟨L,H.near.enters hu hs⟩

theorem Ready.on_graph (H : R.Ready h C) (hu : R.Minimizes h μ) :
    ∀ᵐ sa ∂μ, sa.1 ∈ C.bandSet ∧ sa.2 = C.f sa.1 := by
  have hx : ∀ᵐ q ∂μ, q.1 ∈ C.bandSet :=
    ae_of_ae_map measurable_fst.aemeasurable
      ((show ∀ᵐ s ∂μ.fst, s ∈ μ.fst.support from Measure.support_mem_ae).mono fun _ hs =>
        H.band_support hu hs)
  filter_upwards [hx,(H.prep.verified.2.2.2.2.2 μ hu.1).2.2 (H.prep.min_cost hu)] with q hs ha
  exact ⟨hs,(H.unique hs).mp ha⟩

theorem Ready.stationary_path (H : R.Ready h C) (hu : R.Minimizes h μ)
    (hq : R.Stationary μ Q) :
    ∀ᵐ u ∂Q, (u 0).1.1 ∈ C.bandSet ∧ u = C.trajectory (u 0).1.1 (fun t => (u t).2) := by
  have hm : ∀ᵐ u ∂Q, ∀ t, (u t).1.1 ∈ C.bandSet ∧ (u t).1.2 = C.f (u t).1.1 := by
    apply ae_all_iff.mpr
    intro t
    have he := H.on_graph hu
    rw [← hq.2.1 t] at he
    exact ae_of_ae_map (measurable_pi_apply t).fst.aemeasurable he
  filter_upwards [hm,hq.1.2] with u hu he
  have hx (t) : (u t).1.1 = C.walk (u 0).1.1 (fun t => (u t).2) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [(he t).2.2,(hu t).2,ih]; rfl
  exact ⟨(hu 0).1,funext fun t =>
    Prod.ext (Prod.ext (hx t) ((hu t).2.trans (congrArg C.f (hx t)))) rfl⟩

end OWMR.Retail
