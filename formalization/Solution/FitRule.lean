module

public import Solution.FreePlan

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

open scoped Classical

variable (R : Retail) {L : ℕ+} {z : Seed} {h a : ℝ}

def ready (a : ℝ) (s : R.State L) : Prop := 0 ≤ s.1 ∧ a ≤ R.back s

theorem closed_ready (L : ℕ+) (a : ℝ) : IsClosed {s : R.State L | R.ready a s} :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const R.cont_back)

def send (h a : ℝ) {t : ℕ} (H : History (R.Stock L) R.Flow R.Vec t) : Prop :=
  (∃ i : Fin t, i.val + (L:ℕ) = t ∧ R.ready a (R.project h (H.2 i).1)) ∧
    R.greedy h (R.front (R.project h H.1)) ≤ (R.project h H.1).1

theorem measurable_send (h a : ℝ) (L : ℕ+) (t : ℕ) :
    MeasurableSet {H : History (R.Stock L) R.Flow R.Vec t | R.send h a H} := by
  unfold send
  rw [ofPred_and,ofPred_exists]
  apply MeasurableSet.inter (MeasurableSet.iUnion fun i => ?_)
  · exact measurableSet_le ((R.cont_greedy h).measurable.comp (R.cont_front.measurable.comp
      ((R.cont_project h).measurable.comp measurable_fst))) ((R.cont_project h).measurable.comp
        measurable_fst).fst
  · exact (MeasurableSet.const _).inter ((R.closed_ready L a).measurableSet.preimage
      ((R.cont_project h).measurable.comp ((measurable_pi_apply i).comp measurable_snd).fst))

def fitChoice (h a : ℝ) {t : ℕ} (H : History (R.Stock L) R.Flow R.Vec t) : R.Action :=
  let s := R.project h H.1
  (if R.send h a H then R.greedy h (R.front s) else s.1,min (R.back s) a)

theorem measurable_fitChoice (h a : ℝ) (L : ℕ+) (t : ℕ) :
    Measurable (R.fitChoice (L := L) (t := t) h a) := by
  apply Measurable.prodMk
  · apply Measurable.ite (R.measurable_send h a L t)
    · exact (R.cont_greedy h).measurable.comp (R.cont_front.measurable.comp
        ((R.cont_project h).measurable.comp measurable_fst))
    · exact ((R.cont_project h).measurable.comp measurable_fst).fst
  · exact (R.cont_back.measurable.comp
      ((R.cont_project h).measurable.comp measurable_fst)).min measurable_const

def fitRule (h a : ℝ) : R.Policy L z :=
  ⟨fun _ y => R.decode (R.project h y.2.1) (R.fitChoice h a y.2),fun t =>
    R.cont_decode.measurable.comp (((R.cont_project h).measurable.comp measurable_snd.fst).prodMk
      ((R.measurable_fitChoice h a L t).comp measurable_snd))⟩

theorem fit_capped (hh : h ∈ R.rates) (a : ℝ) {t : ℕ} {H : History (R.Stock L) R.Flow R.Vec t}
    (hH : R.Valid H.1) : R.Capped (R.project h H.1) (R.fitChoice h a H) := by
  have hs := R.physical_project h hH
  unfold fitChoice
  dsimp only
  split_ifs with hf
  · exact ⟨⟨(R.greedy_split hh _).2.1,min_le_left _ _⟩,hf.2⟩
  · exact ⟨⟨hs.1,min_le_left _ _⟩,le_rfl⟩

theorem fit_orders (h a : ℝ) (t : ℕ) (u : z.Ω) (H : History (R.Stock L) R.Flow R.Vec t) :
    ((R.fitRule h a).choose t (u,H)).1 = max (R.U h - a - R.E H.1) 0 := by
  change R.back (R.project h H.1) - min (R.back (R.project h H.1)) a = _
  rw [R.project_back]
  rcases le_total (R.U h - R.E H.1) a with h'|h'
  · rw [min_eq_left h',max_eq_right (by linarith)]; ring
  · rw [min_eq_right h',max_eq_left (by linarith)]; ring

theorem fit_safe (hh : h ∈ R.rates) (a : ℝ) :
    R.Safe {R.U h - a} (R.fitRule (z := z) (L := L) h a) := by
  intro t u H hH
  refine ⟨(R.feasible_decode h H.1 _).mpr (R.fit_capped hh a hH),?_⟩
  rw [R.fit_orders]
  intro ho
  rw [max_eq_left (le_of_not_gt fun hn => by rw [max_eq_right hn.le] at ho; exact lt_irrefl _ ho)]
  exact show R.E H.1 + (R.U h - a - R.E H.1) = R.U h - a by ring

theorem fit_encoding (h a : ℝ) (ξ : R.Stock L) (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.transformed h ξ (R.fitRule h a) ω t).2 =
      R.fitChoice h a (history R.step ξ (R.fitRule h a) ω t) :=
  R.encode_decode h _ _

theorem fit_p (h a : ℝ) (ξ : R.Stock L) (ω : z.Ω × (ℕ → R.Vec)) (t : ℕ) :
    (R.transformed h ξ (R.fitRule h a) ω t).2.2 =
      min (R.back (R.transformed h ξ (R.fitRule h a) ω t).1) a := by
  rw [R.fit_encoding]
  rfl

end OWMR.Retail
