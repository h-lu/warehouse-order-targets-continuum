module

public import Solution.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e b d : ℝ} {V : R.State L → ℝ} {ζ : Tail L}
  {v w : R.Vec}

namespace SmallOffset
variable (H : R.SmallOffset L h r e) (S : R.Detailed (R.edge L + e) e V)
  (hζ : ζ ∈ R.generated L (R.edge L + e))
include H S hζ

theorem open_mono (hbd : b ≤ d) (hd : d ≤ r)
    (P : R.OpenSplit h (R.edge L + e) V ζ b v)
    (Q : R.OpenSplit h (R.edge L + e) V ζ d w) : v ≤ w := by
  by_cases h : w ≤ v
  · have hv := Q.total.trans (Finset.sum_le_sum fun i _ => h i)
    exact (H.open_unique S hζ (hbd.trans hd) P
      ⟨Q.nonneg,hbd.trans Q.total,fun x hx ht =>
        (Q.least _ P.nonneg hv).trans (P.least _ hx ht)⟩).le
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ i, w i ≤ v i from h)
  have hj' := not_le.mp hj
  intro i
  by_contra! hi
  have hn : i ≠ j := by rintro rfl; exact hi.not_ge hj'.le
  obtain ⟨δ,hδ,hl⟩ := exists_between (lt_min (sub_pos.mpr hi) (sub_pos.mpr hj'))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hl
  have hv (i) : v i ∈ Icc 0 r := ⟨P.nonneg i,(P.bound S H.rate H.nonneg hζ i).trans
    (max_le (hbd.trans hd) H.lt.le)⟩
  have hw (i) : w i ∈ Icc 0 r := ⟨Q.nonneg i,(Q.bound S H.rate H.nonneg hζ i).trans
    (max_le hd H.lt.le)⟩
  have h₃ := strict_transfer (H.piece_strict S hζ i) (hw i) (hv i) hδ h₁
  have h₄ := strict_transfer (H.piece_strict S hζ j) (hv j) (hw j) hδ h₂
  have h₅ := P.exchange S hζ hn hδ.le (h₁.le.trans (sub_le_self _ (hw i).1))
  have h₆ := Q.exchange S hζ hn.symm hδ.le (h₂.le.trans (sub_le_self _ (hv j).1))
  linarith

theorem slack_open (P : R.OpenSplit h (R.edge L + e) V ζ b v) (ht : b < ∑ i, v i) :
    R.OpenSplit h (R.edge L + e) V ζ 0 v := by
  refine ⟨P.nonneg,R.sum_nonneg P.nonneg,fun w hw _ => ?_⟩
  have h' : ∀ᶠ t in 𝓝 (0:ℝ), b < (1-t)*(∑ i, v i) + t*(∑ i, w i) :=
    (show Continuous (fun t : ℝ => (1-t)*(∑ i, v i) + t*(∑ i, w i)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using ht))
  obtain ⟨t,h₁,h₂,h₃⟩ := (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧
      b < (1-t)*(∑ i, v i) + t*(∑ i, w i) from Eventually.and self_mem_nhdsWithin
      (eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds zero_lt_one).and h'))).exists
  have hc := H.J_convex S hζ
  have hu := hc.1 P.nonneg hw (sub_nonneg.mpr h₂.le) h₁.le (sub_add_cancel _ _)
  have hm := (P.least _ hu (by rw [sum_mix]; exact h₃.le)).trans
    (hc.2 P.nonneg hw (sub_nonneg.mpr h₂.le) h₁.le (sub_add_cancel _ _))
  simp only [smul_eq_mul] at hm
  apply le_of_mul_le_mul_left _ h₁
  linarith

theorem open_sum (hb : b ∈ Icc 0 r)
    (P : R.OpenSplit h (R.edge L + e) V ζ 0 v)
    (Q : R.OpenSplit h (R.edge L + e) V ζ b w) :
    (∑ i, w i) = max b (∑ i, v i) := by
  rcases Q.total.eq_or_lt with he|hl
  · exact le_antisymm (he.ge.trans (le_max_left _ _)) (max_le Q.total
      (Finset.sum_le_sum fun i _ => H.open_mono S hζ hb.1 hb.2 P Q i))
  · have he := H.open_unique S hζ H.rpos.le (H.slack_open S hζ Q hl) P
    rw [he] at Q ⊢
    exact (max_eq_right Q.total).symm

end SmallOffset
end OWMR.Retail
