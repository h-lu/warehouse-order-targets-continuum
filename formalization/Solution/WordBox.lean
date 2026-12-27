module

public import Solution.ScalarChange

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h : ℝ} {C : R.Control L}
  {s t : R.State L} {n m k : ℕ} {w : Fin n → R.Vec} {D : R.Vec}

variable {x y : Fin n → R.Vec} {j : Fin n} {i : Fin R.n}

def Sides (R : Retail) {n : ℕ} (x y : Fin n → R.Vec) : Prop :=
  ∀ j i, 0 < x j i ∧ x j i < y j i ∧ y j i < R.A i

namespace Sides
variable (E : R.Sides x y)
include E

theorem le : x ≤ y := fun k r => (E k r).2.1.le

theorem inner (hw : w ∈ Icc x y) : R.InnerWord w :=
  fun k r => ⟨(E k r).1.trans_le (hw.1 k r),(hw.2 k r).trans_lt (E k r).2.2⟩

theorem sub : Icc x y ⊆ R.wordBox n := fun _ hw => (E.inner hw).mem

theorem mid : ∃ w, Icc x y ∈ 𝓝 w ∧ w ∈ R.wordBox n := by
  choose z hl hr using fun k r => exists_between (E k r).2.1
  have hz : z ∈ Icc x y := ⟨fun k r => (hl k r).le,fun k r => (hr k r).le⟩
  refine ⟨z,?_,E.sub hz⟩
  have ho : ∀ᶠ v in 𝓝 z, ∀ k r, v k r ∈ Ioo (x k r) (y k r) := eventually_all.mpr fun k =>
    eventually_all.mpr fun r =>
      (show Continuous (fun v : Fin n → R.Vec => v k r) by fun_prop).continuousAt.tendsto
        (Ioo_mem_nhds (hl k r) (hr k r))
  exact ho.mono fun _ hv => ⟨fun k r => (hv k r).1.le,fun k r => (hv k r).2.le⟩

theorem pos : 0 < R.words n (Icc x y) := by
  obtain ⟨z,hz,hw⟩ := E.mid
  have hs : z ∈ (R.words n).support := by rw [R.words_support]; exact hw
  exact (Measure.mem_support_iff_forall _).mp hs _ hz

end Sides

def setEntry (x : Fin n → R.Vec) (j : Fin n) (i : Fin R.n) (v : ℝ) :=
  Function.update x j (Function.update (x j) i v)

@[simp] theorem entry_self (x : Fin n → R.Vec) (j : Fin n) (i : Fin R.n) (v : ℝ) :
    setEntry x j i v j i = v := by simp [setEntry]

theorem entry_other (x : Fin n → R.Vec) {k : Fin n} {r : Fin R.n} (h : (k,r) ≠ (j,i)) (v : ℝ) :
    setEntry x j i v k r = x k r := by
  rcases eq_or_ne k j with rfl|he
  · simp [setEntry,show r ≠ i by simp_all]
  · simp [setEntry,he]

theorem entry_mem {v : ℝ} (hw : w ∈ Icc x y) (hv : v ∈ Icc (x j i) (y j i)) :
    setEntry w j i v ∈ Icc x y := by
  have he (k r) : setEntry w j i v k r ∈ Icc (x k r) (y k r) := by
    rcases eq_or_ne (k,r) (j,i) with hh|hh
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      rwa [entry_self]
    rw [entry_other w hh]; exact ⟨hw.1 k r,hw.2 k r⟩
  exact ⟨fun k r => (he k r).1,fun k r => (he k r).2⟩

@[fun_prop] theorem cont_entry (x : Fin n → R.Vec) (j : Fin n) (i : Fin R.n) :
    Continuous (setEntry x j i) := by
  refine continuous_pi fun k => continuous_pi fun r => ?_
  rcases eq_or_ne (k,r) (j,i) with hh|hh
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    simp only [entry_self]; exact continuous_id
  simp only [entry_other _ hh]; exact continuous_const

end OWMR.Retail
