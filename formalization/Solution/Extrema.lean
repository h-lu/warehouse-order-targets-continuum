module

public import Solution.DayEqual

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a : R.Action}
  {h c d : ℝ} {X : Set (R.State L)} {V W : R.State L → ℝ}

theorem Bellman.restrictX (H : R.Bellman h c V) (hv : ContinuousOn V X)
    (hx : ∀ x ∈ X, R.Reduced x)
    (hi : ∀ x ∈ X, ∀ b, R.Optimal h c V x b → ∀ D ∈ R.box, R.nextState x b D ∈ X) :
    R.RestrictedEquation h c V X := by
  obtain ⟨f,hf⟩ := H.2
  exact ⟨hv,fun x hs => ⟨fun _ ha _ => (H.1 x (hx x hs) _ ha).2,
    f x,hf.2 x (hx x hs),hi x hs _ (hf.2 x (hx x hs))⟩⟩

theorem RestrictedEquation.extreme (H : R.RestrictedEquation h c V X)
    (G : R.RestrictedEquation h d W X)
    (hs : s ∈ X) (hm : IsMaxOn (V-W) X s) :
    c ≤ d ∧ (d ≤ c → ∃ a, R.Optimal h c V s a ∧ R.Optimal h d W s a ∧
      ∀ D ∈ R.box, R.nextState s a D ∈ X ∧ (V-W) (R.nextState s a D) = (V-W) s) := by
  obtain ⟨a,ha,hx⟩ := (G.2 s hs).2
  have h₁ := (H.2 s hs).1 a ha.1 hx
  have h₂ := R.objective_difference h H.1 G.1 hx (k := V s - W s) (fun _ hy => hm hy)
  refine ⟨by linarith [h₂.1,ha.2],fun hc => ⟨a,⟨ha.1,by linarith [h₂.1,ha.2]⟩,
    ha,fun D hd => ⟨hx D hd,h₂.2 (by linarith [ha.2]) D hd⟩⟩⟩

theorem RestrictedEquation.gain (H : R.RestrictedEquation h c V X)
    (G : R.RestrictedEquation h d W X) (hx : IsCompact X) (hne : X.Nonempty) : c = d := by
  obtain ⟨x,hx',hm⟩ := hx.exists_isMaxOn hne (H.1.sub G.1)
  obtain ⟨y,hy,hn⟩ := hx.exists_isMaxOn hne (G.1.sub H.1)
  exact le_antisymm (H.extreme G hx' hm).1 (G.extreme H hy hn).1

/-- Any two solutions agreeing on the gain have a common optimal action at
an extremum of their difference. Every demand preserves that extremum. -/
theorem RestrictedEquation.maximum (H : R.RestrictedEquation h c V X)
    (G : R.RestrictedEquation h c W X) (hs : s ∈ X) (hm : IsMaxOn (V-W) X s) :
    ∃ a, R.Optimal h c V s a ∧ R.Optimal h c W s a ∧ R.nextState s a R.A ∈ X ∧
      IsMaxOn (V-W) X (R.nextState s a R.A) := by
  obtain ⟨a,ha,hb,hd⟩ := (H.extreme G hs hm).2 le_rfl
  obtain ⟨hx,he⟩ := hd R.A ⟨R.A_nonneg,le_rfl⟩
  exact ⟨a,ha,hb,hx,fun y hy => (hm hy).trans_eq he.symm⟩

end OWMR.Retail
