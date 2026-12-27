module

public import Solution.Front

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed}

theorem closed_physical (L : ℕ+) : IsClosed {s : R.State L | R.PhysicalState s} := by
  unfold PhysicalState Antitone
  rw [ofPred_and]
  apply IsClosed.inter (isClosed_le R.cont_front (by fun_prop))
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)

theorem closed_reduced (L : ℕ+) : IsClosed {s : R.State L | R.Reduced s} :=
  (R.closed_physical L).inter (isClosed_le continuous_const continuous_fst)

theorem closed_free (L : ℕ+) : IsClosed {sa : R.Pair L | R.Free sa.1 sa.2} :=
  (isClosed_le (R.cont_front.comp continuous_fst)
    (by fun_prop : Continuous (fun sa : R.Pair L => ∑ i, sa.2.1 i))).inter
    (isClosed_le continuous_snd.snd (R.cont_back.comp continuous_fst))

theorem closed_capped (L : ℕ+) : IsClosed {sa : R.Pair L | R.Capped sa.1 sa.2} :=
  (R.closed_free L).inter (isClosed_le continuous_snd.fst continuous_fst.fst)

theorem closed_allowed (L : ℕ+) : IsClosed {sa : R.Pair L | R.Allowed sa.1 sa.2} :=
  (R.closed_capped L).inter (isClosed_le continuous_const continuous_snd.fst)

theorem closed_reduced_graph (L : ℕ+) :
    IsClosed {sa : R.Pair L | R.Reduced sa.1 ∧ R.Allowed sa.1 sa.2} :=
  ((R.closed_reduced L).preimage continuous_fst).inter (R.closed_allowed L)

theorem closed_valid (L : ℕ+) : IsClosed {ξ : R.Stock L | R.Valid ξ} :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd.snd.fst).inter
      (isClosed_le continuous_const continuous_snd.snd.snd))

theorem closed_feasible (L : ℕ+) :
    IsClosed {sa : R.Stock L × R.Flow | R.Feasible sa.1 sa.2} :=
  (isClosed_le continuous_const continuous_snd.fst).inter
    ((isClosed_le continuous_const continuous_snd.snd).inter
      (isClosed_le continuous_const R.cont_W))

theorem follows_induced {s : R.State L} {π : R.Plan L z} {S : R.State L → Prop}
    {A : R.State L → R.Action → Prop} (hs : IsClosed {s | S s})
    (ha : IsClosed {sa : R.Pair L | A sa.1 sa.2}) (hπ : R.Follows S A s π) :
    ∀ᵐ u ∂R.induced s π, ∀ t, S (u t).1.1 ∧ A (u t).1.1 (u t).1.2 ∧
      (u (t+1)).1.1 = R.nextState (u t).1.1 (u t).1.2 (u t).2 := by
  rw [ae_all_iff]
  intro t
  apply (ae_map_iff (R.record_map (f := R.path s π) (R.path_adapted s π)).aemeasurable ?_).mpr
  · filter_upwards [hπ] with ω hω
    exact ⟨(hω t).1,(hω t).2,R.path_step s π ω t⟩
  · exact (hs.measurableSet.preimage (measurable_pi_apply t).fst.fst).inter
      ((ha.measurableSet.preimage (measurable_pi_apply t).fst).inter
        (measurableSet_eq_fun (measurable_pi_apply (t+1)).fst.fst
          (R.cont_nextState.measurable.comp (measurable_pi_apply t))))

theorem induced_free {s : R.State L} {π : R.Plan L z}
    (hπ : R.Follows R.PhysicalState R.Free s π) : R.FreeLaw (R.induced s π) :=
  ⟨R.induced_fresh s π,R.follows_induced (R.closed_physical L) (R.closed_free L) hπ⟩

theorem induced_lawful {s : R.State L} {π : R.Plan L z}
    (hπ : R.Follows R.Reduced R.Allowed s π) : R.Lawful (R.induced s π) :=
  ⟨R.induced_fresh s π,R.follows_induced (R.closed_reduced L) (R.closed_allowed L) hπ⟩

theorem lawful_free {Q : Measure (R.Process L)} (hQ : R.Lawful Q) : R.FreeLaw Q :=
  ⟨hQ.1,hQ.2.mono fun _ hu t => ⟨(hu t).1.1,(hu t).2.1.1.1,(hu t).2.2⟩⟩

theorem marginal_cost (h : ℝ) (Q : Measure (R.Process L)) (t : ℕ) :
    R.lawCost h (R.marginal Q t) =
      ∫⁻ u, ENNReal.ofReal (R.cost h (u t).1.1 (u t).1.2) ∂Q :=
  lintegral_map (R.cont_cost h).measurable.ennreal_ofReal (measurable_pi_apply t).fst

end OWMR.Retail
