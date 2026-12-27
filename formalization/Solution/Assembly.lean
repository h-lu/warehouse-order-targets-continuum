module

public import Obligations

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

theorem rate_form : rateFormGoal := by
  intro c l u hc hl hlu J hJ x
  have hj : 0 < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu := hl.trans hlu
  have hb : 0 ≤ c + u / (J : ℝ)^2 := by positivity
  by_cases hx : x = ⊤
  · simp [hx]
  rw [ENNReal.ofReal_le_iff_le_toReal hx, ENNReal.le_ofReal_iff_toReal_le hx hb,
    and_iff_right (lt_top_iff_ne_top.mpr hx), le_sub_iff_add_le, sub_le_iff_le_add,
    div_eq_mul_inv, div_eq_mul_inv, add_comm c, add_comm c]

theorem zero_valid (R : Retail) (L : ℕ+) : R.Valid (0 : R.Stock L) := ⟨le_rfl,le_rfl,le_rfl⟩

theorem lower_le_upper (N : ℕ → ℝ≥0∞) : lowerAverage N ≤ upperAverage N :=
  liminf_le_limsup

end OWMR.Retail

namespace OWMR.Tasks
open Retail

/-- Only the indicated physical and relaxed comparisons and a common gain
are needed once the scalar receipt problem is solved. -/
theorem balance_from
    (inputs : ∀ R : Retail, R.receiptGoal ∧
      (∀ (L : ℕ+) (ξ : R.Stock L), R.Valid ξ →
        ∀ (z : Seed) (π : R.Policy L z), R.Safe univ π → R.Admissible univ ξ π) ∧
      R.freeValueGoal ∧ R.fitGoal ∧ R.physicalBalanceGoal ∧
      ∀ L : ℕ+, ∀ h ∈ R.rates, ∃ c, R.Gain L h c) : proposition_3_1_goal := by
  intro R L h hh
  obtain ⟨rcp, safeRun, free, fit, bal, gain⟩ := inputs R
  obtain ⟨-, -, hn, he, a, ha, -, -, -, hiff, -⟩ := rcp L L.pos h hh
  obtain ⟨c,hc⟩ := gain L h hh
  obtain ⟨δ,hδ,hs,hb⟩ := bal L h hh a ha
  have hv := R.zero_valid L
  have hlo : R.receipt L h a + δ ≤ c := by
    apply (ENNReal.ofReal_le_ofReal_iff hc.1).mp
    rw [← hc.2 _ hv]
    apply le_sInf
    rintro _ ⟨z,π,hπ,rfl⟩
    exact (hb _ hv z π hπ).2.trans (lower_le_upper _)
  have hrc : 0 ≤ R.receipt L h a := (hn a).2.2.1
  have hle : R.receipt L h a ≤ c := (le_add_of_nonneg_right hδ).trans hlo
  have hgt (h' : R.threshold L < h) : R.receipt L h a < c :=
    (lt_add_of_pos_right _ (hs (lt_of_not_ge (mt hiff.mp h'.not_ge)))).trans_le hlo
  have hat (h' : h ≤ R.threshold L) :
      c = R.receipt L h a ∧ R.BaseStock L h (R.U h - a) c := by
    obtain ⟨z,π,hπ,ho,ht⟩ := fit L h hh a (hiff.mpr h')
    have hsafe : R.Safe univ π := fun t u H hV =>
      ⟨(hπ t u H hV).1, fun _ => mem_univ _⟩
    have hu : c ≤ R.receipt L h a := by
      apply (ENNReal.ofReal_le_ofReal_iff hrc).mp
      rw [← hc.2 _ hv]
      exact sInf_le (s := {v | ∃ (z : Seed) (π : R.Policy L z),
        R.Admissible univ 0 π ∧ upperAverage (R.N h 0 π) = v})
          ⟨z,π,safeRun L _ hv z π hsafe,(ht _ hv).1⟩
    have eq := le_antisymm hu hle
    exact ⟨eq,z,π,hπ,ho,fun ξ hξ => (ht ξ hξ).1.trans (congrArg ENNReal.ofReal eq.symm)⟩
  exact ⟨a,c,ha,hc,he,hiff,hrc,fun s hS => (free L h hh a ha s hS).2.1,hle,
    ⟨fun eq => le_of_not_gt fun h' => (hgt h').ne eq.symm, fun h' => (hat h').1⟩,
    hgt,fun h' => (hat h').2⟩

theorem assemble_balance : assembleBalance := by
  intro inputs
  apply balance_from
  intro R
  obtain ⟨an,phy,bal,-,val⟩ := inputs R
  obtain ⟨-,free,-,fit,-,comp⟩ := bal
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,family⟩ := val
  refine ⟨an.2.2.2.2.2, fun L ξ hv => (phy.2.1 L ξ hv univ MeasurableSet.univ).2.2.1,
    free, fit, comp, ?_⟩
  intro L h hh
  obtain ⟨g, V, p, M, S, K, hf⟩ := family.2 L {h} (Or.inl ⟨h,hh,rfl⟩)
  exact ⟨g h, (hf h rfl).2.1⟩

theorem assemble_transition : assembleTransition := by
  intro pb inputs R L
  obtain ⟨th,tr⟩ := inputs R
  constructor
  · intro h hh
    have hm : h ∈ R.rates := ⟨hh.1, hh.2.trans (th L L.pos).2.2.2.2.2.2.1.2⟩
    obtain ⟨a,c,-,hc,-,-,-,-,-,-,-,hb⟩ := pb R L h hm
    exact ⟨_,c,hc,hb hh.2⟩
  intro hi
  obtain ⟨η,hη,hu,hr⟩ := tr L hi
  refine ⟨η,hη,hu,?_⟩
  intro h hh
  obtain ⟨C,μ,W,-,-,-,hc⟩ := hr h hh
  exact ⟨C.c,μ,hc⟩

theorem assemble_rate : assembleRate := by
  intro inputs R L hi hd
  obtain ⟨η,hη,hu,hr⟩ := inputs R L hi hd
  refine ⟨η,hη,hu,?_⟩
  intro h hh
  obtain ⟨C,μ,W,-,-,-,hr'⟩ := hr h hh
  exact ⟨C.c,μ,hr'⟩

theorem assemble_supplement : assembleSupplement := by
  intro inputs R
  obtain ⟨an,sf,-,bd,-,-,th,-,-,-,-,-,-,-,ge⟩ := inputs R
  refine ⟨?_,bd.2.2,fun f hf => ⟨th.2 f hf,fun c p β ht => (ge c p β ht).2⟩⟩
  intro L hL
  obtain ⟨-,-,-,-,-,-,hp,he,-⟩ := an.2.2.2.1 L hL
  exact ⟨fun w => (sf.1 L w).2, he, hp.1⟩

end OWMR.Tasks
