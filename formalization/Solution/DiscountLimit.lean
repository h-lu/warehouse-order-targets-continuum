module

public import Solution.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {h β B : ℝ} {s : R.State L} {a : R.Action}

def infiniteValue (h β : ℝ) (s : R.State L) := ⨆ n, R.iter h β n s

theorem infinite_bound (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1)
    (hs : R.Reduced s) (hb : ‖s‖ ≤ B) : R.infiniteValue h β s ≤ R.linearBound h β B :=
  ciSup_le fun n => R.iter_bound hh hβ n hs hb

theorem iter_bdd (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) :
    BddAbove (range fun n => R.iter h β n s) := by
  refine ⟨R.linearBound h β ‖s‖,?_⟩
  rintro _ ⟨n,rfl⟩
  exact R.iter_bound hh hβ _ hs le_rfl

theorem iter_le (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) (n : ℕ) :
    R.iter h β n s ≤ R.infiniteValue h β s :=
  le_ciSup (R.iter_bdd hh hβ hs) _

theorem infinite_nonneg (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) :
    0 ≤ R.infiniteValue h β s := R.iter_le hh hβ hs 0

theorem iter_limit (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) (hs : R.Reduced s) :
    Tendsto (fun n => R.iter h β n s) atTop (𝓝 (R.infiniteValue h β s)) :=
  tendsto_atTop_ciSup (R.iter_mono hh hβ.1 hs) (R.iter_bdd hh hβ hs)

theorem infinite_lsc (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) :
    LowerSemicontinuousOn (R.infiniteValue (L := L) h β) {s | R.Reduced s} :=
  lowerSemicontinuousOn_ciSup (f := R.iter h β) (fun _ hs => R.iter_bdd hh hβ hs)
    (fun n => (R.iter_cont h β n).lowerSemicontinuousOn)

theorem infinite_test (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) :
    R.TestValue (L := L) (R.infiniteValue h β) := by
  have hm := measurable_patch (R.closed_reduced L) (R.infinite_lsc hh hβ)
  refine ⟨hm,fun _ hs => R.infinite_nonneg hh hβ hs,fun s hs a ha => ?_⟩
  let B := max ‖s.2‖ ‖a‖
  have hg : AEStronglyMeasurable (fun D => R.infiniteValue h β (R.nextState s a D)) R.day := by
    refine (hm.comp (R.cont_nextState.measurable.comp
      (measurable_const (a := (s,a)) |>.prodMk measurable_id))).aestronglyMeasurable.congr ?_
    exact R.day_ae.mono fun D hd => R.patch_eq _ (R.next_reduced hs ha hd)
  refine (integrable_const (R.linearBound h β (B+R.total))).mono' hg
    (R.day_ae.mono fun D hd => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (R.infinite_nonneg hh hβ (R.next_reduced hs ha hd))]
  exact R.infinite_bound hh hβ (R.next_reduced hs ha hd)
    (R.norm_next (le_max_left _ _) (le_max_right _ _) hd)

theorem dp_limit (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1)
    (hs : R.Reduced s) (ha : R.Allowed s a) :
    Tendsto (fun n => R.dp h β (R.iter h β n) s a)
      atTop (𝓝 (R.dp h β (R.infiniteValue h β) s a)) := by
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_integral_of_dominated_convergence (fun D => R.infiniteValue h β (R.nextState s a D))
      (fun n => (R.next_integrable (R.iter_cont h β n) hs ha).aestronglyMeasurable)
      ((R.infinite_test hh hβ).int _ hs _ ha)
      (fun n => R.day_ae.mono fun D hd => ?_)
      (R.day_ae.mono fun D hd => R.iter_limit hh hβ (R.next_reduced hs ha hd))))
  have ht := R.next_reduced hs ha hd
  exact (abs_of_nonneg (R.iter_nonneg hh hβ.1 n ht)).le.trans (R.iter_le hh hβ ht n)

theorem dp_lsc (hh : h ∈ R.rates) (hβ : β ∈ Ico 0 1) :
    LowerSemicontinuousOn (fun x : R.Pair L =>
      R.dp h β (R.infiniteValue h β) x.1 x.2) (R.domain L) := by
  intro x hx b hb
  obtain ⟨n,hn⟩ := (tendsto_const_nhds.eventually_lt (R.dp_limit hh hβ hx.1 hx.2) hb).exists
  have he := ((R.dp_continuous h β (R.iter_cont h β n)) x hx).tendsto
  filter_upwards [tendsto_const_nhds.eventually_lt he hn,self_mem_nhdsWithin] with y hy hy'
  exact lt_of_lt_of_le hy (add_le_add_right (mul_le_mul_of_nonneg_left (integral_mono_ae
    (R.next_integrable (R.iter_cont h β n) hy'.1 hy'.2)
    ((R.infinite_test hh hβ).int _ hy'.1 _ hy'.2)
    (R.day_ae.mono fun D hd => R.iter_le hh hβ (R.next_reduced hy'.1 hy'.2 hd) n)) hβ.1) _)

end OWMR.Retail
