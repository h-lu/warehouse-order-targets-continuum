module

public import Solution.FixedStep

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s t : R.State L} {h a β : ℝ}
    {V W U Z : R.State L → ℝ}

namespace FStep

theorem convex (H : R.FStep h a β U V) (ha : a ≤ 0) (hβ : 0 ≤ β)
    (hc : ConvexOn ℝ (R.fixedSet L a) V) : ConvexOn ℝ (R.fixedSet L a) U := by
  refine ⟨hc.1,?_⟩
  intro s hs t ht p q hp hq he
  obtain ⟨x,hx,h₁⟩ := H.eq s hs
  obtain ⟨y,hy,h₂⟩ := H.eq t ht
  have hm := R.mix_allowed hx hy hp hq
  have hxy : p • (x,a) + q • (y,a) = (p • x + q • y,a) :=
    Prod.ext rfl (by simp only [Prod.snd_add,Prod.smul_snd,← add_smul,he,one_smul])
  rw [hxy] at hm
  have hi := (R.fixed_integrable ha H.cont hs hx).const_mul p
  have hj := (R.fixed_integrable ha H.cont ht hy).const_mul q
  have hl := integral_mono_ae
    (R.fixed_integrable ha H.cont (hc.1 hs ht hp hq he) hm) (hi.add hj)
    (R.day_ae.mono fun D hd => by
      simp only [← hxy,R.mix_next _ _ _ _ he,Pi.add_apply]
      exact hc.2 (R.fixed_next ha hs hx hd) (R.fixed_next ha ht hy hd) hp hq he)
  simp only [Pi.add_apply] at hl
  rw [integral_add hi hj,integral_const_mul,integral_const_mul] at hl
  have hcost := R.mix_cost h s t (x,a) (y,a) hp hq he
  rw [hxy] at hcost
  rw [h₁,h₂]
  refine (H.le _ (hc.1 hs ht hp hq he) _ hm).trans ?_
  simp only [dp,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hl hβ]

theorem compare (H : R.FStep h a β U V) (G : R.FStep h a β Z W)
    (ha : a ≤ 0) (hβ : 0 ≤ β) {d : ℝ} (hd : ∀ s ∈ R.fixedSet L a, V s ≤ W s + d)
    (hs : s ∈ R.fixedSet L a) : U s ≤ Z s + β*d := by
  obtain ⟨x,hx,he⟩ := G.eq s hs
  have hj := R.fixed_integrable ha G.cont hs hx
  have hle := integral_mono_ae (R.fixed_integrable ha H.cont hs hx) (hj.add (integrable_const d))
    (R.day_ae.mono fun D hD => hd _ (R.fixed_next ha hs hx hD))
  simp only [Pi.add_apply] at hle
  rw [integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul] at hle
  rw [he]
  refine (H.le s hs x hx).trans ?_
  unfold dp
  linarith [mul_le_mul_of_nonneg_left hle hβ]

theorem mono (H : R.FStep h a β U V) (G : R.FStep h a β Z W)
    (ha : a ≤ 0) (hβ : 0 ≤ β) (hd : ∀ s ∈ R.fixedSet L a, V s ≤ W s)
    (hs : s ∈ R.fixedSet L a) : U s ≤ Z s := by
  simpa only [mul_zero,add_zero] using H.compare G ha hβ (d := 0)
    (by simpa only [add_zero]) hs

theorem trim (H : R.FStep h a β U V) (ha : a ≤ 0) (hh : h ∈ R.rates) (hβ : 0 ≤ β)
    (hv : ∀ s ∈ R.fixedSet L a, ∀ t ∈ R.fixedSet L a, t.2 = s.2 →
      (∀ i, min (s.1 i) (R.LA L) ≤ t.1 i) → V t ≤ V s)
    (hs : s ∈ R.fixedSet L a) (ht : t ∈ R.fixedSet L a)
    (he : t.2 = s.2) (hr : ∀ i, min (s.1 i) (R.LA L) ≤ t.1 i) :
    U t ≤ U s ∧ (∀ v, R.Allowed s (v,a) → U s = R.dp h β V s (v,a) →
      U s ≤ U t → ∀ i, v i ≤ R.LA L) := by
  have he' (v) (hx : R.Allowed s (v,a)) (heq : U s = R.dp h β V s (v,a)) :
      U t ≤ U s ∧ (U s ≤ U t → ∀ i, v i ≤ R.LA L) := by
    have hu := R.trim_allowed (R.LA_pos L).le (R.fixed_iff.mp hs).2.2 hx he hr
    have hi := integral_mono_ae (R.fixed_integrable ha H.cont ht hu)
      (R.fixed_integrable ha H.cont hs hx) (R.day_ae.mono fun D hd =>
        hv _ (R.fixed_next ha hs hx hd) _ (R.fixed_next ha ht hu hd)
          (R.trim_next hx he hd _).1 (R.trim_next hx he hd _).2)
    have hle := H.le _ ht _ hu
    have hc := R.trimAt_cost hh (R.LA_pos L).le hx he
    change U t ≤ R.dp h β V t (R.trimAt (R.LA L) (v,a)) at hle
    unfold dp at heq hle
    have hm := mul_le_mul_of_nonneg_left hi hβ
    exact ⟨by linarith! [hc.1],fun he => hc.2 (by linarith!)⟩
  obtain ⟨u,hu,he⟩ := H.eq s hs
  exact ⟨(he' u hu he).1,fun _ hv he => (he' _ hv he).2⟩

end FStep
end OWMR.Retail
