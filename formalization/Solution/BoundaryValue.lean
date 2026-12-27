module

public import Solution.EndpointPath

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h c P B : ℝ} {F : ℕ → R.State L → ℝ}
  {V W : R.State L → ℝ}

theorem RestrictedEquation.max_peak
    (H : R.RestrictedEquation h c V (R.compactStates L P B))
    (G : R.RestrictedEquation h c W (R.compactStates L P B))
    (hp : ∀ s ∈ R.compactStates L P B, ∀ a, R.Optimal h c V s a → R.Optimal h c W s a →
      a.2 = R.boundaryP s)
    (hP : 0 < P) (hB : P + R.LA L + R.total < B) :
    ∃ s ∈ R.compactStates L P B, R.Peak s ∧ IsMaxOn (V-W) (R.compactStates L P B) s := by
  let X := R.compactStates L P B
  let T := {s ∈ X | IsMaxOn (V-W) X s}
  obtain ⟨hc,hn⟩ := R.compact_box hP hB
  obtain ⟨s,hs,hm⟩ := hc.exists_isMaxOn hn (H.1.sub G.1)
  have h : ∀ y ∈ T, ∃ a, R.Allowed y a ∧ a.2 = R.boundaryP y ∧ R.nextState y a R.A ∈ T := by
    intro y hy
    obtain ⟨a,ha,hb,he⟩ := H.maximum G hy.1 hy.2
    exact ⟨a,ha.1,hp _ hy.1 _ ha hb,he⟩
  obtain ⟨x,hx,ht⟩ := R.reaches_peak (T := T) ⟨s,hs,hm⟩ (fun _ hy => hy.1) h
  exact ⟨x,hx.1,ht,hx.2⟩

theorem Interior.boundary_unique (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) (hP : 0 < P)
    (hB : P + R.LA L + R.total < B)
    (G : R.RestrictedEquation (R.threshold L) c V (R.compactStates L P B)) :
    c = R.receipt L (R.threshold L) (R.edge L) ∧
      ∃ k : ℝ, ∀ s ∈ R.compactStates L P B, V s = R.boundaryValue F s + k := by
  let X := R.compactStates L P B
  let W := R.boundaryValue F
  have E := (H.boundary_bellman hf).restrictX (X := X)
    ((H.boundary_cont hf).mono fun _ hs => hs.1)
    (fun _ hs => hs.1) (fun _ hs _ ha _ hd => H.boundary_next hf hP hB hs ha hd)
  obtain ⟨hc,hn⟩ := R.compact_box hP hB
  have he := G.gain E hc hn
  subst c
  obtain ⟨x,hx,h₁,h₂⟩ := G.max_peak E (fun _ hs _ _ ha => (H.dispatch hf hs.1 ha).1) hP hB
  obtain ⟨y,hy,h₃,h₄⟩ := E.max_peak G (fun _ hs _ ha _ => (H.dispatch hf hs.1 ha).1) hP hB
  obtain ⟨a,_,ha,hx',hm⟩ := G.maximum E hx h₂
  obtain ⟨b,hb,_,hy',hl⟩ := E.maximum G hy h₄
  have heq := R.peak_merge h₁ h₃ (H.dispatch hf hx.1 ha).1 (H.dispatch hf hy.1 hb).1
    (H.boundary_split hf (R.peak_band hx h₁) ha) (H.boundary_split hf (R.peak_band hy h₃) hb)
  rw [← heq] at hl
  refine ⟨rfl,(V-W) (R.nextState x a R.A),fun s hs => ?_⟩
  have hu := hm hs
  have hd := hl hs
  simp only [Pi.sub_apply,mem_ofPred_eq] at hu hd
  unfold W
  rw [Pi.sub_apply]
  linarith

theorem boundaryValue_proof (R : Retail) : R.boundaryValueGoal := by
  intro L H h c F hf
  refine ⟨H.boundary_cont hf,H.boundary_bellman hf,fun _ hs _ ha => (H.dispatch hf hs ha).1,
    fun P B hP hB => ⟨fun _ hs _ ha _ hd => H.boundary_next hf hP hB hs ha hd,
      fun _ hs _ ha => H.boundary_split hf hs ha,fun _ _ => H.boundary_unique hf hP hB⟩⟩

end OWMR.Retail
