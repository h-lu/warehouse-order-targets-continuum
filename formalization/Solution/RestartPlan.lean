module

public import Solution.Obstruction

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {z : Seed} {L : ℕ+}

def delayed (z : Seed) (k : ℕ) (ω : z.Ω × (ℕ → R.Vec)) :=
  (ω.1,R.future z k ω)

theorem delay_adapted (z : Seed) (k t : ℕ) :
    Measurable[R.info z (k+t),R.info z t] (R.delayed z k) := by
  apply Measurable.of_comap_le
  unfold info
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  refine Measurable.prodMk (R.seed_adapted z _) ?_
  exact @Measurable.of_eval _ _ _ (R.info z (k+t)) _ _ fun i =>
    R.demand_adapted z (Nat.add_lt_add_left i.isLt k)

theorem restart_law {τ : z.Ω × (ℕ → R.Vec) → ℕ} (hτ : R.EntryDate z τ) :
    MeasurePreserving (fun ω => R.delayed z (τ ω) ω) (R.experiment z) (R.experiment z) := by
  let f := fun ω => (τ ω,ω.1)
  have hf : Measurable f := hτ.1.1.prodMk measurable_fst
  have hu : MeasurePreserving (fun ω => (f ω,R.future z (τ ω) ω)) (R.experiment z)
      (((R.experiment z).map f).prod R.stream) :=
    ⟨hf.prodMk (measurable_at_index hτ.1.1 (R.measurable_future z)),
      (R.restart_proof z τ hτ).2 z.Ω (fun _ ω => ω.1) (R.seed_adapted z)⟩
  have hs : MeasurePreserving Prod.snd ((R.experiment z).map f) z.law := by
    refine ⟨measurable_snd,?_⟩
    rw [Measure.map_map measurable_snd hf]
    exact measurePreserving_fst.map_eq
  exact (hs.prod (MeasurePreserving.id _)).comp hu

theorem paste_entry {τ : z.Ω × (ℕ → R.Vec) → ℕ} (hτ : R.EntryDate z τ)
    (f : ℕ → z.Ω × (ℕ → R.Vec) → R.Action)
    (g : ℕ → ℕ → z.Ω × (ℕ → R.Vec) → R.Action)
    (hf : ∀ t, Measurable[R.info z t] (f t))
    (hg : ∀ k j, Measurable[R.info z (k+j)] (g k j)) :
    ∃ π : R.Plan L z, ∀ᵐ ω ∂R.experiment z, ∀ s,
      (∀ t < τ ω, (R.path s π ω t).2 = f t ω) ∧
      ∀ j, (R.path s π ω (τ ω+j)).2 = g (τ ω) j ω := by
  choose B hB he using hτ.2
  let A := fun t k => (B k).indicator (fun ω => g k (t-k) ω - f t ω)
  let y := fun ω t => f t ω + ∑ k ∈ Finset.range (t+1), A t k ω
  have hy (t : ℕ) : Measurable[R.info z t] (fun ω => y ω t) := by
    refine (hf t).add (Finset.measurable_fun_sum (f := A t) _ (fun k hk => ?_))
    have hkt := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h := hg k (t-k)
    rw [Nat.add_sub_of_le hkt] at h
    exact (h.sub (hf t)).indicator (R.info_mono z hkt _ (hB k))
  obtain ⟨π,hπ⟩ := R.implement (R.nextState (L := L)) y hy
  refine ⟨π,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hω
  intro s
  have ha (t k : ℕ) (hk : k ≠ τ ω) : A t k ω = 0 :=
    indicator_of_notMem (mt (hω k).mpr (Ne.symm hk)) _
  constructor
  · intro t ht
    rw [path,hπ]
    change f t ω + _ = _
    rw [Finset.sum_eq_zero (fun k hk => ha t k (by have := Finset.mem_range.mp hk; omega)),add_zero]
  · intro j
    rw [path,hπ]
    unfold y
    rw [Finset.sum_eq_single_of_mem (τ ω) (Finset.mem_range.mpr (by omega))
      (fun k _ => ha _ k), show A (τ ω+j) (τ ω) ω = _ from indicator_of_mem
        ((hω _).mp rfl) (fun x => g (τ ω) (τ ω+j-τ ω) x - f (τ ω+j) x),
      Nat.add_sub_cancel_left,add_sub_cancel]

end OWMR.Retail
