module

public import Solution.Segment

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

def InnerWord (R : Retail) {n : ℕ} (x : Fin n → R.Vec) : Prop :=
  ∀ j i, 0 < x j i ∧ x j i < R.A i

theorem InnerWord.mem (hw : R.InnerWord w) : w ∈ R.wordBox n :=
  fun j => ⟨fun i => (hw j i).1.le,fun i => (hw j i).2.le⟩

theorem InnerWord.nhds (hw : R.InnerWord w) : R.wordBox n ∈ 𝓝 w := by
  have ho : ∀ᶠ y in 𝓝 w, ∀ j i, y j i ∈ Ioo 0 (R.A i) := eventually_all.mpr fun j =>
    eventually_all.mpr fun i =>
      (show Continuous (fun x : Fin n → R.Vec => x j i) by fun_prop).continuousAt.tendsto (Ioo_mem_nhds (hw j i).1 (hw j i).2)
  exact ho.mono fun _ hx => InnerWord.mem hx

theorem InnerWord.append {x : Fin m → R.Vec} (hw : R.InnerWord w) (hx : R.InnerWord x) :
    R.InnerWord (Fin.append w x) := by
  intro j
  by_cases hj : j.val < n
  · rw [show j = Fin.castAdd m (⟨j.val,hj⟩ : Fin n) from rfl,Fin.append_left]
    exact hw _
  · let i : Fin m := ⟨j.val-n,by omega⟩
    rw [show j = Fin.natAdd n i from Fin.ext (Nat.add_sub_of_le (not_lt.mp hj)).symm,Fin.append_right]
    exact hx _

theorem inner_near (hw : w ∈ R.wordBox n) {p : (Fin n → R.Vec) → Prop}
    (hp : ∀ᶠ x in 𝓝[R.wordBox n] w, p x) : ∃ x, R.InnerWord x ∧ p x := by
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhdsWithin_iff.mp hp
  have hc (j : Fin n) (i : Fin R.n) :
      max 0 (w j i - ε) < min (R.A i) (w j i + ε) := by
    have h₀ : 0 ≤ w j i := (hw j).1 i
    exact max_lt (lt_min (R.positive i).1 (by linarith))
      (lt_min (by linarith [(hw j).2 i]) (by linarith))
  choose x h₁ h₂ using fun j i => exists_between (hc j i)
  have hi : R.InnerWord x := fun j i => ⟨(max_lt_iff.mp (h₁ j i)).1,(lt_min_iff.mp (h₂ j i)).1⟩
  refine ⟨x,hi,hb ⟨(dist_pi_lt_iff he).mpr fun j => (dist_pi_lt_iff he).mpr fun i => ?_,hi.mem⟩⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(max_lt_iff.mp (h₁ j i)).2,(lt_min_iff.mp (h₂ j i)).2]

theorem inner_difference {f : (Fin n → R.Vec) → ℝ} (hw : w ∈ R.wordBox n)
    (hf : ContinuousOn f (R.wordBox n))
    (hl : ¬∀ᶠ x in 𝓝[R.wordBox n] w, f x = f w) {ε : ℝ} (he : 0 < ε) :
    ∃ x y, R.InnerWord x ∧ R.InnerWord y ∧ dist x w < ε ∧ dist y w < ε ∧ f x ≠ f y := by
  have hb : ∀ᶠ y in 𝓝[R.wordBox n] w, dist y w < ε :=
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ he)
  obtain ⟨z,hz,hz',hm⟩ := ((not_eventually.mp hl).and_eventually
    (hb.and self_mem_nhdsWithin)).exists
  have hh {u : Fin n → R.Vec} (hu : dist u w < ε) :
      ∀ᶠ y in 𝓝[R.wordBox n] u, dist y w < ε :=
    eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hu)
  obtain ⟨x,hx,hx',hd⟩ := inner_near hm ((hh hz').and ((hf _ hm).tendsto.eventually_ne hz))
  obtain ⟨y,hy,hy',ht⟩ := inner_near hw (hb.and ((hf _ hw).tendsto.eventually_ne hd.symm))
  exact ⟨x,y,hx,hy,hx',hy',ht.symm⟩

end OWMR.Retail
