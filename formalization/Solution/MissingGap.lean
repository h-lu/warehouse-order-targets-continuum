module

public import Solution.MissingWord

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h r e c b : ℝ} {V : R.State L → ℝ}
  {ζ : Tail L} {B w : R.Vec} {t : Tail L → R.Vec} {l : Tail L → ℝ → R.Vec}
  {f : R.State L → R.Vec} {s : R.State L} {D : ℕ → R.Vec} {u : R.Vec}

namespace CapProblem
variable (P : R.CapProblem h r e c V t l)
variable (he : 0 < e) (U : R.Room L h (R.edge L + e) e t l)
  (i : Fin R.n) (hi : R.A i = R.d)
include P he U hi

theorem missing_gap :
    let a := R.edge L + e
    let ζ := R.wordTail L a 1 le_rfl (R.missingWord L i)
    (∑ k, t ζ k) < e ∧ t (R.highTail L a) i < l ζ e i := by
  intro a ζ
  by_cases hL : (L:ℕ) = 1
  · have hz : ζ = R.highTail L a := by
      funext j
      have := j.isLt
      omega
    rw [hz]
    exact ⟨U.2 hL,by simpa only [ite_eq_left hL] using U.1 i⟩
  have H := P.offset
  have hd : R.Dormant a e ζ := R.missing_last_gap (by have := L.pos; omega)
    a e (by linarith [H.small,H.lt,H.rpos]) i hi
  have hz := hd.generated
  have hl := H.open_unique P.details hz H.lt.le (P.opt hz ⟨he.le,H.lt.le⟩)
    (P.static_opt hz (le_add_of_nonneg_left R.d_pos.le) (.inr hd))
  rw [P.dormant_zero hd,hl]
  exact ⟨by simpa using he,by simpa only [ite_eq_right hL] using U.1 i⟩

theorem near_missing :
    let a := R.edge L + e
    let z := R.wordTail L a 0 (by decide)
    let y := R.wordTail L a 1 le_rfl
    let b := fun w => a + R.X L w
    ∀ᶠ w in 𝓝[R.wordBox L] (R.missingWord L i),
      (∑ k, t (y w) k) < b w ∧ b w < r ∧ t (z w) i + w (lastDate L) i < l (y w) (b w) i := by
  intro a z y b
  let w := R.missingWord L i
  let W := 𝓝[R.wordBox L] w
  have hw : w ∈ R.wordBox L := R.missing_mem _ _
  have hb : b w = e := R.missing_front L i hi e
  have h₀ : Tendsto b W (𝓝 (b w)) :=
    (continuous_const.add (R.cont_X L)).continuousWithinAt
  have h₁ : Tendsto (fun x => t (z x)) W (𝓝 (t (z w))) :=
    (P.sep.1.comp' (R.cont_wordTail L a 0 (by decide)).continuousOn
      (fun _ hx => R.word_gen hx a _ _)) w hw
  have h₂ : Tendsto (fun x => t (y x)) W (𝓝 (t (y w))) :=
    (P.sep.1.comp' (R.cont_wordTail L a 1 le_rfl).continuousOn
      (fun _ hx => R.word_gen hx a _ _)) w hw
  have h₃ : Tendsto (fun x => ∑ k, t (y x) k) W (𝓝 (∑ k, t (y w) k)) :=
    tendsto_finsetSum _ (fun k _ => h₂.apply_nhds k)
  have hp : b w ∈ Ioo 0 r := hb ▸ ⟨he,P.offset.lt⟩
  have hs : ∀ᶠ x in W, b x ∈ Ioo 0 r := h₀ (Ioo_mem_nhds hp.1 hp.2)
  have hy : Tendsto y W (𝓝 (y w)) := (R.cont_wordTail _ _ _ _).continuousWithinAt
  have hl : Tendsto (fun x => l (y x) (b x)) W (𝓝 (l (y w) (b w))) := by
    refine (P.splits.1 (y w,b w) ⟨R.word_gen hw a 1 le_rfl,Ioo_subset_Icc_self hp⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds h₀,?_⟩)
    filter_upwards [hs,self_mem_nhdsWithin] with x hx hm
    exact ⟨R.word_gen hm _ _ _,Ioo_subset_Icc_self hx⟩
  have hd : Tendsto (fun x : Fin L → R.Vec => x (lastDate L) i) W (𝓝 (w (lastDate L) i)) :=
    (show Continuous (fun x : Fin L → R.Vec => x (lastDate L) i) by fun_prop).continuousWithinAt
  obtain ⟨h₄,h₅⟩ := P.missing_gap he U i hi
  have h₆ : t (z w) i + w (lastDate L) i < l (y w) (b w) i := by
    rw [hb,show z w = R.highTail L a from R.missing_first _ _ _,
      show w (lastDate L) i = 0 by unfold w; rw [R.missing_last,Function.update_self],
      add_zero]
    exact h₅
  exact ((h₃.eventually_lt h₀ (h₄.trans_eq hb.symm)).and
    ((hs.mono fun _ hx => hx.2).and (((h₁.apply_nhds i).add hd).eventually_lt (hl.apply_nhds i) h₆)))

end CapProblem
end OWMR.Retail
