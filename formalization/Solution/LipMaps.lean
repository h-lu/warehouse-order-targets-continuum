module

public import Solution.PerturbedPlan

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

/-- Global Lipschitz continuity with no prescribed constant. -/
def HasLip {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∃ K, LipschitzWith K f

namespace HasLip
variable {X Y Z : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {f : X → Y} {g : X → Z} {ι : Type}

theorem ident (X : Type) [PseudoMetricSpace X] : HasLip (fun x : X => x) :=
  ⟨_,LipschitzWith.id⟩

theorem const (c : Y) : HasLip (fun _ : X => c) := ⟨_,LipschitzWith.const c⟩

theorem cont (hf : HasLip f) : Continuous f := by
  obtain ⟨_,h⟩ := hf
  exact h.continuous

theorem comp {k : Y → Z} (hk : HasLip k) (hf : HasLip f) : HasLip (fun x => k (f x)) := by
  obtain ⟨_,h⟩ := hk
  obtain ⟨_,h'⟩ := hf
  exact ⟨_,h.comp h'⟩

theorem prod (hf : HasLip f) (hg : HasLip g) : HasLip (fun x => (f x,g x)) := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,h'⟩ := hg
  exact ⟨_,h.prodMk h'⟩

theorem fst {f : X → Y × Z} (hf : HasLip f) : HasLip (fun x => (f x).1) :=
  HasLip.comp (k := Prod.fst) ⟨_,LipschitzWith.prod_fst⟩ hf

theorem snd {f : X → Y × Z} (hf : HasLip f) : HasLip (fun x => (f x).2) :=
  HasLip.comp (k := Prod.snd) ⟨_,LipschitzWith.prod_snd⟩ hf

theorem eval [Fintype ι] {f : X → (ι → Y)} (hf : HasLip f) (i : ι) :
    HasLip (fun x => f x i) :=
  HasLip.comp (k := Function.eval (β := fun _ => Y) i) ⟨_,LipschitzWith.eval _⟩ hf

theorem pi [Fintype ι] {f : X → ι → Y} (hf : ∀ i, HasLip (fun x => f x i)) : HasLip f := by
  choose K hK using hf
  refine ⟨∑ i, K i,LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (by positivity)).mpr fun i => ?_⟩
  exact ((hK i).weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))).dist_le_mul x y

variable {E : Type} [SeminormedAddCommGroup E] {p q : X → E}

theorem add (hp : HasLip p) (hq : HasLip q) : HasLip (fun x => p x + q x) := by
  obtain ⟨_,h⟩ := hp
  obtain ⟨_,h'⟩ := hq
  exact ⟨_,h.add h'⟩

theorem sub (hp : HasLip p) (hq : HasLip q) : HasLip (fun x => p x - q x) := by
  obtain ⟨_,h⟩ := hp
  obtain ⟨_,h'⟩ := hq
  exact ⟨_,h.sub h'⟩

theorem sum (s : Finset ι) {f : X → ι → E} (hf : ∀ i, HasLip (fun x => f x i)) :
    HasLip (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

theorem mul {f : X → ℝ} (hf : HasLip f) (c : ℝ) : HasLip (fun x => c * f x) := by
  have hl : HasLip (fun a : ℝ => c * a) := by
    refine ⟨‖c‖₊,lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_⟩
    rw [← mul_sub,norm_mul]; exact le_rfl
  exact hl.comp hf

theorem max {p q : X → ℝ} (hp : HasLip p) (hq : HasLip q) :
    HasLip (fun x => max (p x) (q x)) := by
  obtain ⟨_,h⟩ := hp
  obtain ⟨_,h'⟩ := hq
  exact ⟨_,h.max h'⟩

theorem min {p q : X → ℝ} (hp : HasLip p) (hq : HasLip q) :
    HasLip (fun x => min (p x) (q x)) := by
  obtain ⟨_,h⟩ := hp
  obtain ⟨_,h'⟩ := hq
  exact ⟨_,h.min h'⟩

end HasLip
end OWMR.Retail
