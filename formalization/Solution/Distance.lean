module

public import Solution.AverageOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


variable {P : Finset ℝ} {x y r : ℝ}

theorem distanceTo_eq (P : Finset ℝ) (x : ℝ) :
    distanceTo P x = min 1 (Metric.infDist x P) := by
  simp only [distanceTo,sInf_image',Metric.infDist_eq_iInf,Real.dist_eq]

theorem distanceTo_cont (P : Finset ℝ) : Continuous (distanceTo P) := by
  simp_rw [funext (distanceTo_eq P)]
  exact continuous_const.min (Metric.continuous_infDist_pt _)

theorem distanceTo_mem (P : Finset ℝ) (x : ℝ) : distanceTo P x ∈ Icc 0 1 := by
  rw [distanceTo_eq]
  exact ⟨le_min zero_le_one Metric.infDist_nonneg,min_le_left _ _⟩

theorem distanceTo_le (hy : y ∈ P) (x : ℝ) : distanceTo P x ≤ trunc (x-y) := by
  rw [distanceTo_eq,trunc,← Real.dist_eq]
  exact min_le_min le_rfl (Metric.infDist_le_dist_of_mem hy)

def tubes (P : Finset ℝ) (r : ℝ) := ⋃ y ∈ P, Icc (y-r) (y+r)

theorem tubes_compact (P : Finset ℝ) (r : ℝ) : IsCompact (tubes P r) :=
  P.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)

theorem tubes_measure (P : Finset ℝ) (hr : 0 ≤ r) :
    volume.real (tubes P r) ≤ (P.card:ℝ)*(2*r) := by
  refine (measureReal_biUnion_finset_le P (fun y => Icc (y-r) (y+r))).trans ?_
  have he (y : ℝ) : volume.real (Icc (y-r) (y+r)) = 2*r := by
    rw [Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  simp [he]

theorem tubes_away (hp : P.Nonempty) (hr : r ≤ 1) (hx : x ∉ tubes P r) :
    r ≤ distanceTo P x := by
  rw [distanceTo_eq]
  refine le_min hr ((Metric.le_infDist hp).mpr ?_)
  intro y hy
  by_contra! h
  rw [Real.dist_eq,abs_lt] at h
  exact hx (mem_iUnion₂.mpr ⟨y,hy,by constructor <;> linarith⟩)

theorem distance_proof : distanceGoal := by
  intro a b hab
  let d := min 1 ((b-a)/4)
  have hd : 0 < d := lt_min zero_lt_one (by linarith)
  refine ⟨(b-a)/2*d,mul_pos (by linarith) hd,fun J hj P hp hc =>
    ⟨distanceTo_cont P,distanceTo_mem P,?_⟩⟩
  let r := d/(J:ℝ)
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hjp : (0:ℝ) < J := by linarith
  have hr : 0 < r := div_pos hd hjp
  have hr' : r ≤ 1 := (div_le_self hd.le hj').trans (min_le_left _ _)
  have hu : volume.real (tubes P r) ≤ (b-a)/2 := by
    refine (tubes_measure P hr.le).trans ((mul_le_mul_of_nonneg_right
      (show (P.card:ℝ) ≤ J by exact_mod_cast hc) (by positivity)).trans ?_)
    have h : (J:ℝ)*(2*r) = 2*d := by unfold r; field_simp
    rw [h]
    linarith [show d ≤ (b-a)/4 from min_le_right _ _]
  let S := Icc a b \ tubes P r
  have hm := (tubes_compact P r).measurableSet
  have hs : (b-a)/2 ≤ volume.real S := by
    have h₁ := measureReal_inter_add_sdiff hm (μ := volume) (s := Icc a b) isCompact_Icc.measure_lt_top.ne
    rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab.le)] at h₁
    have h₂ := measureReal_mono (inter_subset_right (s := Icc a b))
      (tubes_compact P r).measure_lt_top.ne (μ := volume)
    unfold S
    linarith
  have hi : IntegrableOn (distanceTo P) (Icc a b) volume :=
    (distanceTo_cont P).continuousOn.integrableOn_compact isCompact_Icc
  have hss : S ⊆ Icc a b := sdiff_subset
  have hl := setIntegral_ge_of_const_le (measurableSet_Icc.inter hm.compl)
    (measure_ne_top_of_subset hss (isCompact_Icc.measure_lt_top.ne : volume (Icc a b) ≠ ⊤))
    (fun _ hx => tubes_away hp hr' hx.2) (hi.mono_set hss)
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right hs hr.le).trans (hl.trans (setIntegral_mono_set hi
    (Eventually.of_forall fun x => (distanceTo_mem P x).1) (Eventually.of_forall fun _ h => hss h)))

end OWMR.Retail
