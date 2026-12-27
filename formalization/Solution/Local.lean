module

public import Solution.CompareValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

theorem span_proof : R.spanGoal := by
  intro L I hI
  obtain ⟨Γ,P,S,M,hP,hΓ,hb⟩ := R.discountBounds_proof L I hI
  choose C hC hc using fun B : ℝ => R.boundaryComparison_proof L I hI
    (max B 0) (le_max_right _ _)
  let K := fun B => max ((C B)*(C B)) (S B)
  refine ⟨Γ,P,S,K,M,hP,hΓ,?_⟩
  intro h hh β hβ m V H
  obtain ⟨hg,hv,ha⟩ := hb h hh β hβ m V H
  refine ⟨hg,fun B hB => ?_,ha⟩
  have h0 := R.zero_reduced L
  have hS := (hv B hB 0 h0 (by simpa)).1.trans (hv B hB 0 h0 (by simpa)).2
  refine ⟨hS,hS.trans (le_max_right _ _),hv B hB,?_⟩
  have hd (s t : R.State L) (hs : R.Reduced s) (ht : R.Reduced t) (hs' : ‖s‖ ≤ B)
      (ht' : ‖t‖ ≤ B) : V t - V s ≤ K B * ‖s-t‖ := by
    rcases le_total ‖s-t‖ 1 with hst | hst
    · obtain ⟨f,_,hf⟩ := H.2.2.2.2.2.2
      obtain ⟨z,π,hu,hπ,he⟩ := (hf s hs).2.2
      have he' : ∀ᵐ ω ∂R.experiment z, ∀ k,
          V (R.path s π ω k).1 = R.dp h β V (R.path s π ω k).1 (R.path s π ω k).2 := by
        filter_upwards [hu,hπ] with ω hω hp k
        rw [hω]; exact (hf _ (hp k).1).2.1
      obtain ⟨ρ,τ,hρ,hm,hτ,hr⟩ := hc B h hh β hβ m V H s t hs ht
        (hs'.trans (le_max_left _ _)) (ht'.trans (le_max_left _ _)) hst z π hπ he'
      exact (R.value_difference (hI.rate hh) ⟨by linarith [hβ.1],hβ.2⟩ H hs ht he hρ (hC B).le
        hm hτ (hr.mono fun _ hw j => (hw j).2.2.2)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · refine le_trans ?_ (le_mul_of_one_le_right (hS.trans (le_max_right _ _)) hst)
      exact le_trans (by linarith [(hv B hB t ht ((norm_snd_le _).trans ht')).2,H.lower hs])
        (le_max_right _ _)
  intro s t hs ht hs' ht'
  obtain ⟨hu,hl⟩ := And.intro (hd s t hs ht hs' ht') (hd t s ht hs ht' hs')
  rw [norm_sub_rev] at hl
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end OWMR.Retail
