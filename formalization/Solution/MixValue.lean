module

public import Solution.Mix

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β : ℝ} {s t : R.State L} {a b : R.Action}
  {u v : ℝ} {U V : R.State L → ℝ}

theorem mix_dp (h : ℝ) (hβ : 0 ≤ β)
    (hi : ∀ s, R.Reduced s → ∀ a, R.Allowed s a →
      Integrable (fun D => V (R.nextState s a D)) R.day)
    (hc : ConvexOn ℝ {s | R.Reduced s} V)
    (hs : R.Reduced s) (ht : R.Reduced t) (ha : R.Allowed s a) (hb : R.Allowed t b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v = 1) :
    R.dp h β V (u • s + v • t) (u • a + v • b) ≤
      u * R.dp h β V s a + v * R.dp h β V t b := by
  have hp := (hi s hs a ha).const_mul u
  have hq := (hi t ht b hb).const_mul v
  have hl := integral_mono_ae (hi _ (hc.1 hs ht hu hv he) _ (R.mix_allowed ha hb hu hv))
    (hp.add hq) (R.day_ae.mono fun D hD => by
      simpa only [R.mix_next _ _ _ _ he,Pi.add_apply,smul_eq_mul] using
        (show V (R.nextState (u • s + v • t) (u • a + v • b) D) ≤
            u * V (R.nextState s a D) + v * V (R.nextState t b D) by
          rw [R.mix_next _ _ _ _ he]
          exact hc.2 (R.next_reduced hs ha hD) (R.next_reduced ht hb hD) hu hv he))
  simp only [Pi.add_apply] at hl
  rw [integral_add hp hq,integral_const_mul,integral_const_mul] at hl
  unfold dp
  linarith [mul_le_mul_of_nonneg_left hl hβ,R.mix_cost h s t a b hu hv he]

theorem convex_stage (hβ : 0 ≤ β) (H : R.Stage h β U V)
    (hc : ConvexOn ℝ {s | R.Reduced s} V) : ConvexOn ℝ {s | R.Reduced s} U := by
  refine ⟨hc.1,?_⟩
  intro s hs t ht u v hu hv he
  obtain ⟨a,ha,he₁⟩ := H.eq s hs
  obtain ⟨b,hb,he₂⟩ := H.eq t ht
  rw [he₁,he₂]
  exact (H.le _ (hc.1 hs ht hu hv he) _ (R.mix_allowed ha hb hu hv)).trans
    (R.mix_dp h hβ H.integrable hc hs ht ha hb hu hv he)

theorem convex_iter (L : ℕ+) (hh : h ∈ R.rates) (hβ : 0 ≤ β) (n : ℕ) :
    ConvexOn ℝ {s | R.Reduced s} (R.iter (L := L) h β n) := by
  induction n with
  | zero => exact convexOn_const _ (R.convex_reduced _)
  | succ n ih => exact R.convex_stage hβ (R.iter_stage hh hβ n) ih

theorem convex_infinite (L : ℕ+) (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) :
    ConvexOn ℝ {s | R.Reduced s} (R.infiniteValue (L := L) h β) := by
  refine ⟨R.convex_reduced _,?_⟩
  intro s hs t ht u v hu hv he
  exact le_of_tendsto_of_tendsto
    (R.iter_limit hh hβ ((R.convex_reduced L) hs ht hu hv he))
    ((tendsto_const_nhds.mul (R.iter_limit hh hβ hs)).add
      (tendsto_const_nhds.mul (R.iter_limit hh hβ ht)))
    (Eventually.of_forall fun n => (R.convex_iter _ hh hβ.1 n).2 hs ht hu hv he)

end OWMR.Retail
