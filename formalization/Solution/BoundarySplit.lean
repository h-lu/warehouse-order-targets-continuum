module

public import Solution.ThinBand

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {s : R.State L} {a : R.Action}
    {h P B : ℝ} {F : ℕ → R.State L → ℝ}

theorem DispatchMin.thin (H : R.DispatchMin h F s a) (hf : R.FiniteValues h 1 F)
    (hh : h ∈ R.rates) (hs : R.Thin s) (hp : a.2 ≤ R.edge L) :
    R.Split h (R.front s) a.1 := by
  have hg := R.greedy_split hh (R.front s)
  let b : R.Action := (R.greedy h (R.front s),a.2)
  have hb : R.Allowed s b := ⟨⟨⟨hg.2.1,H.1.1.1.2⟩,R.split_fits hh hg hs.1.2 hs.2.2⟩,hg.1⟩
  have he : (∫ D, F ((L:ℕ)-1) (R.nextState s b D) ∂R.day) =
      ∫ D, F ((L:ℕ)-1) (R.nextState s a D) ∂R.day :=
    integral_congr_ae (R.day_ae.mono fun D hd => hf.thin_eq hh (Nat.sub_le _ _)
      (R.thin_next hs hp H.1 hd) (R.thin_next hs (a := b) hp hb hd) rfl)
  have hle := H.2.ge.trans (hf.dispatch_le hs.1 hb)
  rw [objective,objective,he,add_le_add_iff_right] at hle
  exact ⟨H.1.2,H.1.1.1.1,le_antisymm (hle.trans_eq hg.2.2) (R.m_le hh H.1.1.1.1)⟩

theorem Interior.boundary_split (H : R.Interior L)
    (hf : R.FiniteValues (R.threshold L) 1 F) (hs : s ∈ R.band L P B 0)
    (ha : R.Optimal (R.threshold L) (R.receipt L (R.threshold L) (R.edge L))
      (R.boundaryValue F) s a) :
    a.1 = R.staticSplit (R.threshold L) (R.front s) := by
  have ht := R.thin_of_zero hs
  obtain ⟨he,hm⟩ := H.dispatch hf ht.1 ha
  have hh := hm.thin hf H.rate ht (he.trans_le (R.boundaryP_bounds s).2.2)
  have hle := H.room.le.trans (sub_le_sub_left (max_le ht.2.1.front R.d_pos.le) _)
  exact (R.split_unique H.rate hle hh).trans (R.static_eq hle)

end OWMR.Retail
