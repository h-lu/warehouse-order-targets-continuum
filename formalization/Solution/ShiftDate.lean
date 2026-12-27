module

public import Solution.LawLower

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {z : Seed} {τ : z.Ω × (ℕ → R.Vec) → ℕ}

theorem EntryDate.add (H : R.EntryDate z τ) (j : ℕ) :
    R.EntryDate z (fun ω => τ ω + j) := by
  obtain ⟨hτ,k,θ,hk,hθ,hb⟩ := H.1
  refine ⟨⟨hτ.add measurable_const,k+j,θ,by omega,hθ,fun n => ?_⟩,fun t => ?_⟩
  · cases n with
    | zero => simp only [zero_mul,pow_zero,ENNReal.ofReal_one]; exact prob_le_one
    | succ n =>
      refine (measure_mono ?_).trans (hb (n+1))
      intro ω hω
      simp only [mem_ofPred_eq,Nat.mul_add,Nat.succ_mul] at hω ⊢
      omega
  · rcases lt_or_ge t j with ht|ht
    · exact ⟨∅,@MeasurableSet.empty _ (R.info z t),Eventually.of_forall fun ω =>
        iff_of_false (show ¬ τ ω + j = t by omega) (notMem_empty _)⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨A,hA,he⟩ := H.2 u
    exact ⟨A,R.info_mono z (Nat.le_add_left _ _) _ hA,he.mono fun _ h =>
      (show _ + j = j+u ↔ _ = u by omega).trans h⟩

variable (R)

theorem entry_day {Y : Type} [MeasurableSpace Y] (ht : R.EntryDate z τ)
    (x : z.Ω × (ℕ → R.Vec) → ℕ → Y)
    (hx : ∀ t, Measurable[R.info z t] (fun ω => x ω t)) :
    MeasurePreserving (fun ω => (x ω (τ ω),ω.2 (τ ω))) (R.experiment z)
      (((R.experiment z).map (fun ω => x ω (τ ω))).prod R.day) := by
  let g := fun ω => (τ ω,x ω (τ ω))
  have hg : Measurable g := ht.1.1.prodMk
    (measurable_at_index ht.1.1 (fun t => R.info_measurable (hx t)))
  have he : MeasurePreserving (fun ω => (g ω,R.future z (τ ω) ω)) (R.experiment z)
      (((R.experiment z).map g).prod R.stream) :=
    ⟨hg.prodMk (measurable_at_index ht.1.1 (R.measurable_future z)),
      (R.restart_proof z τ ht).2 Y (fun t ω => x ω t) hx⟩
  have h := joint_image he measurable_snd
  exact ((MeasurePreserving.id _).prod (R.stream_eval 0)).comp h

end OWMR.Retail
