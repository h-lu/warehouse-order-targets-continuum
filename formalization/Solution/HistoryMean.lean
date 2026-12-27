module

public import Solution.StrictHistory

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a r e c : ℝ} {V W : R.State L → ℝ}
  {f : R.State L → R.Vec} {s : R.State L} {u : R.Vec}

theorem strict_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g k : Ω → ℝ}
    {O : Set Ω} (hi : Integrable g μ) (hj : Integrable k μ) (hl : g ≤ᵐ[μ] k)
    (hp : 0 < μ O) (ht : ∀ᵐ x ∂μ, x ∈ O → g x < k x) :
    (∫ x, g x ∂μ) < ∫ x, k x ∂μ := by
  have hn : 0 ≤ᵐ[μ] fun x => k x - g x := hl.mono fun _ hx => sub_nonneg.mpr hx
  have hu : O ≤ᵐ[μ] Function.support (fun x => k x - g x) :=
    ht.mono fun _ hx h => (sub_pos.mpr (hx h)).ne'
  have hh := (integral_pos_iff_support_of_nonneg_ae hn (hj.sub hi)).mpr (hp.trans_le (measure_mono_ae hu))
  rw [integral_sub hj hi] at hh
  exact sub_pos.mp hh

theorem FixedValue.prehistory (G : R.FixedValue h a c W) (C : R.Constructed h c V) (ha : a ≤ 0)
    (hs : s ∈ R.maximalGap a V W) (F : R.FixedSelector h a c W f) (hu : u ∈ R.box) :
    R.beforeOrder a f s u ∈ R.maximalGap a V W := by
  have he (n : ℕ) : R.fixedWalk a f s (fun _ => R.A) n ∈ R.maximalGap a V W := by
    induction n with
    | zero => exact hs
    | succ n ih => exact (G.keeps C ha ih (F.2 _ ih.1)).2 _ R.upper_box
  exact (G.keeps C ha (he L) (F.2 _ (he L).1)).2 _ hu

theorem FixedValue.history_neutral (G : R.FixedValue h a c W) (C : R.Constructed h c V)
    (hc : R.Gain L h c) (hh : h ∈ R.rates) (ha : a ∈ Ioo (-R.LA L) 0)
    (hs : s ∈ R.maximalGap a V W) (F : R.FixedSelector h a c W f)
    (hu : u ∈ R.box) (hx : 0 < ∑ i, u i) : R.Neutral h a W (R.stream.map (R.atReceipt a f s u)) := by
  have hy := G.prehistory C ha.2.le hs F hu
  obtain ⟨Q,HQ,hm⟩ := F.walk_law ha.2.le hy.1
  have hN := (R.neutral_proof L h hh a ha c V W C hc G).2.2 _ hy
  have hn := hN.2 (by rw [R.before_back]; exact lt_add_of_pos_right _ hx) Q HQ
  rw [hm] at hn
  exact hn

theorem Neutral.left_bound (F : R.FixedSelector h a c V f)
    (N : R.Neutral h a V (R.stream.map (R.atReceipt a f s u))) :
    (∫ D, R.leftW h a V (R.atReceipt a f s u D) ∂R.stream) ≤ h :=
  (integral_map (F.receipt_meas s u).aemeasurable N.1.aestronglyMeasurable).ge.trans N.2.2.2.1

theorem Neutral.right_bound (F : R.FixedSelector h a c V f)
    (N : R.Neutral h a V (R.stream.map (R.atReceipt a f s u))) :
    h ≤ ∫ D, R.rightW h a V (R.atReceipt a f s u D) ∂R.stream :=
  N.2.2.2.2.trans (integral_map (F.receipt_meas s u).aemeasurable N.2.1.aestronglyMeasurable).le

theorem slopeM_congr (R : Retail) (h a : ℝ) (V : R.State L → ℝ) {x y : R.State L}
    (he : x.2 = y.2) : R.slopeM h a V x = R.slopeM h a V y := by
  unfold slopeM tail front
  rw [he]

end OWMR.Retail
