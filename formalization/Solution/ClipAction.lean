module

public import Solution.Restart

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {z : Seed} {h : ℝ}

theorem implement_feedback {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] (step : S → A → R.Vec → S)
    (f : z.Ω × (ℕ → R.Vec) → ℕ → A)
    (hf : ∀ t, Measurable[R.info z t] (fun ω => f ω t))
    (F : S → A → A) (hF : Measurable (fun y : S × A => F y.1 y.2)) :
    ∃ π : Rule z S A R.Vec, ∀ s ω t, (play step s π ω t).2 =
      F (play step s π ω t).1 (f ω t) := by
  choose g hg he using fun t => (hf t).exists_eq_measurable_comp
  let π : Rule z S A R.Vec :=
    ⟨fun t u => F u.2.1 (g t (R.pastInputs (z := z) t u)),fun t =>
      hF.comp (measurable_snd.fst.prodMk ((hg t).comp (R.measurable_pastInputs t)))⟩
  refine ⟨π,fun s ω t => ?_⟩
  change F _ (g t (R.pastInputs (z := z) t (ω.1,history step s π ω t))) = _
  rw [R.pastInputs_history, ← show f ω t = g t (R.prior z t ω) from congrFun (he t) ω]
  rfl

def clipAction (s : R.State L) (a : R.Action) : R.Action :=
  (fun i => max (a.1 i) (min (s.1 i) 0), a.2)

@[fun_prop] theorem cont_clipAction :
    Continuous (fun x : R.Pair L => R.clipAction x.1 x.2) := by
  unfold clipAction
  fun_prop

theorem clip_policy (h : ℝ) (ξ : R.Stock L) (π : R.Policy L z) :
    ∃ π' : R.Policy L z, ∀ ω t, (R.transformed h ξ π' ω t).2 =
      R.clipAction (R.transformed h ξ π' ω t).1 (R.transformed h ξ π ω t).2 := by
  choose g hg he using fun t => (R.transformed_adapted h ξ π t).snd.exists_eq_measurable_comp
  let π' : R.Policy L z := ⟨fun t u =>
      let s := R.project h u.2.1
      R.decode s (R.clipAction s (g t (R.pastInputs (z := z) t u))), by
    intro t
    have hs := (R.cont_project (L := L) h).measurable
    exact R.cont_decode.measurable.comp ((hs.comp measurable_snd.fst).prodMk
      (R.cont_clipAction.measurable.comp ((hs.comp measurable_snd.fst).prodMk
        ((hg t).comp (R.measurable_pastInputs t)))))⟩
  refine ⟨π',fun ω t => ?_⟩
  have hπ : (R.run ξ π' ω t).2 = R.decode (R.project h (R.run ξ π' ω t).1)
      (R.clipAction (R.project h (R.run ξ π' ω t).1)
        (g t (R.pastInputs (z := z) t (ω.1,history R.step ξ π' ω t)))) := rfl
  rw [R.pastInputs_history, ← show (R.transformed h ξ π ω t).2 = g t (R.prior z t ω)
    from congrFun (he t) ω] at hπ
  exact (congrArg (R.encode h (R.run ξ π' ω t).1) hπ).trans (R.encode_decode _ _ _)

theorem phi_down (hh : h ∈ R.rates) (i : Fin R.n) {x y : ℝ} (hy : y ≤ 0) (hxy : x ≤ y) :
    R.phi h i y ≤ R.phi h i x := by
  have hle := R.deriv_Gi_mono i (show R.u i h ≤ R.u i h - y by linarith)
  rw [R.deriv_at_u i (R.price_of_rate hh)] at hle
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hle) (sub_nonpos.mpr hxy))).trans
      (support_line (R.convex_phi i h) (R.hasDerivAt_phi i h y) x)

theorem phi_clip (hh : h ∈ R.rates) (i : Fin R.n) (x r : ℝ) :
    R.phi h i (max x (min r 0)) ≤ R.phi h i x := by
  rcases le_total x (min r 0) with h'|h'
  · rw [max_eq_right h']
    exact R.phi_down hh i (min_le_right _ _) h'
  · rw [max_eq_left h']

end OWMR.Retail
