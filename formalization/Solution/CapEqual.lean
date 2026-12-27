module

public import Solution.CapSlack

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e : ℝ} {V U : R.State L → ℝ}
  {ζ : Tail L} {D v w : R.Vec}

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (P : R.FStep h (R.edge L + e) 1 U V)
  (S : R.Detailed (R.edge L + e) e V) (hζ : ζ ∈ R.generated L (R.edge L + e)) (hd : D ∈ R.box)
include H P S hζ hd

theorem equal_caps (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : ∀ i, v i = w i ∨ max (R.front (R.fixedNext (R.edge L + e) ζ 0 D)) e ≤ min (v i) (w i) + D i) :
    U (R.fixedNext (R.edge L + e) ζ v D) = U (R.fixedNext (R.edge L + e) ζ w D) := by
  have h₁ := H.successor hζ hv hd
  have h₂ := H.successor hζ hw hd
  have h₃ := SmallOffset.renew hζ v hd
  have h₄ := SmallOffset.renew hζ w hd
  refine le_antisymm (P.clipped_le S H.rate H.nonneg h₁ h₂ h₄ rfl fun i => ?_)
    (P.clipped_le S H.rate H.nonneg h₂ h₁ h₃ rfl fun i => ?_)
  · rcases he i with h|h
    · exact (min_le_right _ _).trans_eq (congrArg (· + D i) h.symm)
    · exact (min_le_left _ _).trans (h.trans (add_le_add_left (min_le_left _ _) _))
  · rcases he i with h|h
    · exact (min_le_right _ _).trans_eq (congrArg (· + D i) h)
    · exact (min_le_left _ _).trans (h.trans (add_le_add_left (min_le_right _ _) _))

theorem flat_caps (i : Fin R.n) (x : ℝ) (hx : e ≤ x) :
    U (R.fixedNext (R.edge L + e) ζ (R.atOne e i x) D) =
    U (R.fixedNext (R.edge L + e) ζ (R.allAt e) D) := by
  refine H.equal_caps P S hζ hd (R.one_nonneg H.nonneg _ (H.nonneg.trans hx))
    (R.all_nonneg H.nonneg) ?_
  intro j
  rcases eq_or_ne j i with rfl|hj
  · right
    rw [R.atOne_self,allAt,min_eq_right hx,add_comm e]
    exact max_le (SmallOffset.cap_le hζ 0 hd _) (le_add_of_nonneg_left (hd.1 _))
  · exact .inl (R.atOne_other hj _ _)

theorem static_caps
    (hz : r ≤ R.front (R.fixedNext (R.edge L + e) ζ 0 D) ∨
      R.Dormant (R.edge L + e) e (R.tail (R.fixedNext (R.edge L + e) ζ 0 D)))
    (hl : R.staticSplit h (R.front (R.fixedNext (R.edge L + e) ζ 0 D)) ≤ D) (hv : 0 ≤ v) :
    U (R.fixedNext (R.edge L + e) ζ v D) = U (R.fixedNext (R.edge L + e) ζ (R.allAt e) D) := by
  let a := R.edge L + e
  let b := R.front (R.fixedNext a ζ 0 D)
  have hb : b ≤ R.d + e := (SmallOffset.front_le hζ 0 D).trans
    (sub_le_self _ (sub_nonneg.mpr (R.sum_le_total hd)))
  have hs := H.static_le hb
  have hu (w : R.Vec) (hw : 0 ≤ w) :
      U (R.fixedNext a ζ w D) =
        R.refCost h - h*b + R.fixedJ h a V (R.tail (R.fixedNext a ζ 0 D)) (R.staticSplit h b) := by
    have hx := H.successor hζ hw hd
    have hy : R.Allowed (R.fixedNext a ζ w D) (R.staticSplit h b,a) :=
      ⟨⟨⟨hs.2.1,hx.2.1⟩,hl.trans (le_add_of_nonneg_left hw)⟩,hs.1⟩
    exact P.attains hx hy fun x h' =>
      H.free_static S (SmallOffset.renew hζ 0 hd) hb hz h'.2 h'.1.1.1
  exact (hu v hv).trans (hu _ (R.all_nonneg H.nonneg)).symm

theorem large_caps (hb : r ≤ R.front (R.fixedNext (R.edge L + e) ζ 0 D)) (hv : 0 ≤ v) :
    U (R.fixedNext (R.edge L + e) ζ v D) = U (R.fixedNext (R.edge L + e) ζ (R.allAt e) D) :=
  H.static_caps P S hζ hd (.inl hb)
    (fun i => ((R.singleCap_proof L h r e H ζ hζ 0 le_rfl D hd).2.2.2.2.2.1 hb i).le) hv

theorem small_caps (hb : R.front (R.fixedNext (R.edge L + e) ζ 0 D) ≤ r)
    (hD : ∀ i, r ≤ D i) (hv : 0 ≤ v) :
    U (R.fixedNext (R.edge L + e) ζ v D) = U (R.fixedNext (R.edge L + e) ζ (R.allAt e) D) :=
  H.equal_caps P S hζ hd hv (R.all_nonneg H.nonneg) fun i =>
    .inr ((max_le hb H.lt.le).trans ((hD i).trans
      (le_add_of_nonneg_left (le_min (hv i) H.nonneg))))

end SmallOffset
end OWMR.Retail
