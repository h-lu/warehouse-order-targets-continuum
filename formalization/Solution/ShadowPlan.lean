module

public import Solution.ShadowCost

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {s : R.State L} {π : R.Plan L z}

theorem fill_date (z : Seed) (c : ℝ) (m : ℕ) :
    ∃ τ, R.EntryDate z τ ∧ ∀ᵐ ω ∂R.experiment z, ∀ t, τ ω ≤ t ↔ ω ∈ R.filled z c m t :=
  R.entry_date (R.filled z c m) (R.filled_measurable z c m)
    ((R.experiment_ae z).mono fun _ h _ _ => R.filled_mono h) c m
    (Eventually.of_forall fun _ _ => id)

def idle (s : R.State L) (t : ℕ) (ω : z.Ω × (ℕ → R.Vec)) : R.Action :=
  (s.1 + R.cumulative ω.2 t, R.back s + ∑ i, R.cumulative ω.2 t i)

theorem idle_adapted (s : R.State L) (t : ℕ) :
    Measurable[R.info z t] (R.idle (z := z) s t) :=
  (measurable_const.add (R.cum_adapted z t)).prodMk (measurable_const.add
    (Finset.measurable_fun_sum _ (fun i _ => (measurable_pi_apply i).comp (R.cum_adapted z t))))

def copyChoice (s y : R.State L) (π : R.Plan L z) (k j : ℕ) (ω : z.Ω × (ℕ → R.Vec)) :
    R.Action :=
  let a := (R.path s π (R.delayed z k ω) j).2
  (if j < (L:ℕ) then (R.idle y (k+j) ω).1 else a.1, a.2)

theorem copy_adapted (s y : R.State L) (π : R.Plan L z) (k j : ℕ) :
    Measurable[R.info z (k+j)] (R.copyChoice s y π k j) := by
  have hm := (R.path_adapted s π j).snd.comp (R.delay_adapted z k j)
  exact (Measurable.ite (MeasurableSet.const _) (R.idle_adapted y _).fst hm.fst).prodMk hm.snd

theorem shadow_plan (hπ : R.Follows R.PhysicalState R.Capped s π) {y : R.State L}
    (hy : R.PhysicalState y) :
    ∃ (ρ : R.Plan L z), ∃ τ, R.EntryDate z τ ∧
      ∀ᵐ ω ∂R.experiment z, R.Shadows ω.2 (τ ω)
        (R.path s π (R.delayed z (τ ω) ω)) (R.path y ρ ω) := by
  let c := max (R.back s - R.back y) (∑ i, |(y.1 - s.1) i|)
  obtain ⟨τ,ht,hE⟩ := R.fill_date z c 0
  obtain ⟨ρ,hr⟩ := R.paste_entry (L := L) ht (R.idle y) (R.copyChoice s y π)
    (R.idle_adapted y) (R.copy_adapted s y π)
  refine ⟨ρ,τ,ht,?_⟩
  filter_upwards [R.experiment_ae z,hE,hr,(R.restart_law ht).quasiMeasurePreserving.ae hπ]
    with ω hd he hu hs
  have hw := ((he _).mp (le_refl (τ ω))).2
  have ha := hu y
  refine ⟨hd,fun j => (hs j).2,R.path_step _ _ _,R.path_step y ρ ω,hy,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have hi := (R.neg_le_abs_sum (y.1 - s.1) i).trans ((le_max_right _ _).trans (hw i))
    change s.1 i ≤ y.1 i + R.cumulative ω.2 (τ ω) i
    rw [Pi.sub_apply] at hi
    linarith
  · obtain ⟨i⟩ := R.index_exists
    rw [R.path_zero,R.path_zero,add_comm,← sub_le_iff_le_add]
    exact (le_max_left _ _).trans ((hw i).trans (R.coord_le_sum (R.cum_nonneg hd _) i))
  · intro t ht'
    rcases lt_or_ge t (τ ω) with h|h
    · rw [ha.1 t h]; rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ha.2,copyChoice]
    simp only [ite_eq_left (show j < (L:ℕ) by omega)]
    rfl
  · intro t ht'
    rw [ha.1 t ht']; rfl
  · intro j
    rw [ha.2]; rfl
  · intro j hj
    rw [ha.2,copyChoice]
    simp only [ite_eq_right (not_lt.mpr hj)]

end OWMR.Retail
