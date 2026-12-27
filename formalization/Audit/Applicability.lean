module

public import Solution

/-!
A nonvacuity test for (2.15), the density hypotheses and the two sides
of the transition. This file is only a client of the completed solution.
Take the symmetric case on page 8 with two unit-interval demands, unit
retail leads and unit retail rates. The supplier lead is arbitrary.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Applicability

private def uniform : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by simp [Real.volume_Icc]⟩⟩

private theorem full : (uniform : Measure ℝ).support = Icc 0 1 := by
  change (volume.restrict (Icc (0 : ℝ) 1)).support = Icc 0 1
  refine Subset.antisymm ?_ ?_
  · exact Measure.support_restrict_subset.trans
      (inter_subset_left.trans isClosed_Icc.closure_eq.subset)
  · have h := Measure.interior_inter_support (μ := (volume : Measure ℝ))
      (s := Icc (0 : ℝ) 1)
    rw [interior_Icc, Measure.support_eq_univ, inter_univ] at h
    simpa [closure_Ioo (zero_ne_one : (0:ℝ) ≠ 1)] using
      closure_minimal h Measure.isClosed_support

private def stores : Retail where
  n := 2
  two := le_rfl
  lead := fun _ => 1
  A := fun _ => 1
  H := fun _ => 1
  P := fun _ => 1
  positive := fun _ => ⟨one_pos,one_pos,one_pos⟩
  demand := fun _ => uniform
  atomless := fun _ => by
    have : NullSingletonClass (uniform : Measure ℝ) := by
      change NullSingletonClass (volume.restrict (Icc (0:ℝ) 1))
      infer_instance
    exact Retail.noAtoms_of_nullSingleton _
  full := fun _ => full

private theorem density (i : Fin stores.n) :
    Retail.DensityOn (stores.demand i) (Icc 0 (stores.A i)) (fun _ => 1) := by
  refine ⟨measurable_const.indicator measurableSet_Icc,fun _ _ => zero_le_one,?_⟩
  change (volume.restrict (Icc (0:ℝ) 1)).restrict (Icc 0 1) =
    (volume.restrict (Icc 0 1)).withDensity (fun _ => ENNReal.ofReal 1)
  rw [Measure.restrict_restrict measurableSet_Icc, inter_self, ENNReal.ofReal_one]
  exact withDensity_one.symm

private theorem closed : stores.ClosedDensities :=
  fun i => ⟨fun _ => 1, density i, continuousOn_const, fun _ _ => one_pos⟩

private theorem reflection (i : Fin stores.n) :
    stores.shortfall i = (stores.demand i : Measure ℝ) := by
  have h : MeasurePreserving (fun x : ℝ => 1-x) volume volume :=
    ⟨by fun_prop, Measure.map_sub_left_eq_self volume 1⟩
  have he : (fun x : ℝ => 1-x) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have h' := h.restrict_preimage (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  rw [he] at h'
  exact h'.map_eq

private theorem symmetry (i : Fin stores.n) :
    MeasurePreserving (fun y : ℝ => 2-y) (stores.retailLaw i) (stores.retailLaw i) := by
  let f : (Fin 2 → stores.Vec) → ℝ := fun w => ∑ t, w t i
  have hm : Measurable f := by unfold f; fun_prop
  have h : stores.shortWords 2 = stores.words 2 := by
    rw [stores.shortWords_pi, funext reflection]
    rfl
  have he : (fun y : ℝ => 2-y) ∘ f = f ∘ stores.shortWord 2 := by
    ext w
    simp only [Function.comp_def, f, Retail.shortWord, Fin.sum_univ_two]
    change 2 - (w 0 i + w 1 i) = (1 - w 0 i) + (1 - w 1 i)
    ring
  refine ⟨by fun_prop, ?_⟩
  change ((stores.words 2).map f).map _ = (stores.words 2).map f
  rw [Measure.map_map (by fun_prop) hm, he, ← Measure.map_map hm (stores.cont_shortWord 2).measurable]
  exact congrArg (Measure.map f) h

private theorem endpoint (i : Fin stores.n) : stores.endpoint i = 2 := by
  unfold Retail.endpoint
  have h : (stores.lead i : ℕ) = 1 := rfl
  rw [h, show stores.A i = 1 from rfl]
  norm_num

private theorem median (i : Fin stores.n) : stores.u i 0 = 1 := by
  have he : (fun y : ℝ => 2-y) ⁻¹' Iic 1 = Ici 1 := by
    ext x
    simp only [mem_preimage,mem_Iic,mem_Ici]
    constructor <;> intro <;> linarith
  have hp := (symmetry i).measureReal_preimage
    (measurableSet_Iic (a := (1:ℝ))).nullMeasurableSet
  rw [he, ← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ] at hp
  apply (stores.F_strict i).injOn (stores.u_mem i stores.zero_price)
    (show (1:ℝ) ∈ Icc 0 (stores.endpoint i) by rw [endpoint]; norm_num)
  rw [(stores.u_inverse i (stores.price_mem i stores.zero_price)).2.1]
  change ((1:ℝ) + 0) / (1+1) = (stores.retailLaw i).real (Iic 1)
  linarith

private theorem total_facts :
    stores.U (-stores.Pmin) = 0 ∧ stores.U 0 = 2 ∧ stores.U stores.Hmin = 4 ∧ stores.d = 1 := by
  have lo (i : Fin stores.n) : stores.u i (-stores.Pmin) = 0 := by
    have he : stores.Pmin = stores.P i := (stores.min_index stores.P).choose_spec.1
    rw [he, stores.u_left]
  have hi (i : Fin stores.n) : stores.u i stores.Hmin = 2 := by
    have he : stores.Hmin = stores.H i := (stores.min_index stores.H).choose_spec.1
    rw [he, stores.u_right]
    exact endpoint i
  refine ⟨by simp [Retail.U,lo], ?_, ?_, (stores.min_index stores.A).choose_spec.1⟩
  · simp only [Retail.U, median, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change (2:ℕ) • (1:ℝ) = 2
    norm_num
  · simp only [Retail.U, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change (2:ℕ) • (2:ℝ) = 4
    norm_num

private theorem interior_rates (L : ℕ+) : stores.Interior L := by
  obtain ⟨hlo,hmid,hhi,hd⟩ := total_facts
  have h₀ := stores.deriv_G_U stores.zero_price
  have hf : 0 < deriv stores.G (stores.U stores.Hmin - stores.d) := by
    apply h₀.symm.trans_lt
    apply stores.deriv_G_strict
    all_goals norm_num [hlo,hmid,hhi,hd]
  have hb : 0 < stores.B L stores.Hmin := by
    refine lt_of_lt_of_le hf ?_
    have hmono := integral_mono_ae
      (integrable_const (μ := stores.words L) (deriv stores.G (stores.U stores.Hmin - stores.d)))
      (stores.integrable_B L stores.Hmin) ((stores.words_ae L).mono fun _ hw =>
        stores.deriv_G_mono (sub_le_sub_left (stores.Z_le hw) _))
    simpa only [integral_const,probReal_univ,one_smul,Retail.B] using hmono
  obtain ⟨h,_,hc,_⟩ := stores.cutoff L.pos
  refine ⟨lt_of_le_of_ne h.2 (fun he => hb.not_ge (he ▸ hc)), ?_⟩
  have hu := stores.U_strict stores.zero_price (stores.price_of_rate h) h.1
  have hl := stores.U_strict.monotoneOn (stores.price_of_rate h) stores.price_high h.2
  apply (stores.deriv_G_U stores.price_low).symm.trans_lt
  apply stores.deriv_G_strict
  all_goals first | constructor <;> linarith | linarith

private theorem local_sums : ∃ f, stores.LocalY f := by
  choose f hf using (stores.curvature_proof closed).2.1
  refine ⟨f,fun i => ?_⟩
  have hsub : Ioo (stores.u i 0 - 1/2) (stores.u i 0 + 1/2) ⊆ Ioo 0 (stores.endpoint i) := by
    rw [median, endpoint]
    exact Ioo_subset_Ioo (by norm_num) (by norm_num)
  exact ⟨1/2,by norm_num,(hf i).1.mono measurableSet_Ioo hsub,(hf i).2.1.mono hsub,
    fun x hx => ((hf i).2.2 x (hsub hx)).1⟩

private theorem tail_expansion : stores.PowerTails (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  intro i
  refine ⟨one_pos,one_pos,1,fun _ => 0,one_pos,Asymptotics.isLittleO_zero _ _,?_⟩
  rw [reflection]
  simpa only [sub_self,Real.rpow_zero,one_mul,zero_mul,add_zero] using
    (density i).mono measurableSet_Ioo (Ioo_subset_Icc_self (a := (0:ℝ)) (b := 1))

/-- The data satisfy all three optional hypotheses simultaneously. -/
public theorem hypotheses_jointly_realized :
    ∃ R : Retail, R.n = 2 ∧ R.ClosedDensities ∧ (∀ L : ℕ+, R.Interior L) ∧
      (∃ f, R.LocalY f) ∧ R.PowerTails (fun _ => 1) (fun _ => 1) (fun _ => 0) :=
  ⟨stores, rfl, closed, interior_rates, local_sums, tail_expansion⟩

/-- Exercise all four unconditional proofs on a common instance. Intersect the
two right neighborhoods and identify the gains and laws by uniqueness. -/
public theorem apply_four :
    ∃ R : Retail, R.n = 2 ∧ R.ClosedDensities ∧
      (∀ L : ℕ+, R.Interior L ∧
        (∃ S c, R.Gain L (R.threshold L) c ∧ R.BaseStock L (R.threshold L) S c) ∧
        ∃ h ∈ Ioo (R.threshold L) R.Hmin,
          ∃ (a c : ℝ) (μ : Measure (R.Pair L)), R.BestReceipt L h a ∧
            R.receipt L h a < c ∧ R.RightConclusions h c μ ∧ Retail.HasAC (R.targets h μ) ∧
            ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ J : ℕ, 2 ≤ J → ∀ ξ : R.Stock L, R.Valid ξ →
              R.gJ h J ξ < ⊤ ∧
              l * ((J : ℝ)^2)⁻¹ ≤ (R.gJ h J ξ).toReal - c ∧
              (R.gJ h J ξ).toReal - c ≤ u * ((J : ℝ)^2)⁻¹) ∧
      ∃ f, R.LocalY f ∧ Asymptotics.IsEquivalent atTop R.threshold (fun L => R.kappa f * R.EZ L) ∧
        Asymptotics.IsEquivalent atTop R.EZ (R.gammaScale (fun _ => 1) (fun _ => 1) (fun _ => 0)) := by
  obtain ⟨R,hn,hd,hI,⟨f,hf⟩,ht⟩ := hypotheses_jointly_realized
  have supp := supplement_proposition_1 R
  obtain ⟨first,second⟩ := supp.2.2 f hf
  refine ⟨R,hn,hd,fun L => ?_,f,hf,first,second _ _ _ ht⟩
  have hp := (supp.1 _ L.pos).2.2
  obtain ⟨left,right⟩ := theorem_2_3 R L
  refine ⟨hI L,left _ ⟨hp,le_rfl⟩,?_⟩
  obtain ⟨ε,hε,he,transition⟩ := right (hI L)
  obtain ⟨δ,hδ,_,rate⟩ := theorem_2_4 R L (hI L) hd
  obtain ⟨h,h₀,h₁⟩ := exists_between (lt_add_of_pos_right (R.threshold L) (lt_min hε hδ))
  have hs := h₁.trans_le (add_le_add_right (min_le_left _ _) _)
  have ht' := h₁.trans_le (add_le_add_right (min_le_right _ _) _)
  have high := hs.trans he
  obtain ⟨c,μ,hμ⟩ := transition h ⟨h₀,hs⟩
  obtain ⟨d,ν,hν,hac,l,u,hl,hu,bounds⟩ := rate h ⟨h₀,ht'⟩
  obtain ⟨a,g,ha,hg,_,_,_,_,_,_,gap,_⟩ := proposition_3_1 R L h ⟨hp.trans h₀,high.le⟩
  have eg : g = c := hg.unique hμ.1
  have ed : d = c := hν.1.unique hμ.1
  have en : ν = μ := hμ.2.2.1 _ hν.2.1
  subst g d ν
  refine ⟨h,⟨h₀,high⟩,a,c,μ,ha,gap h₀,hμ,hac,l,u,hl,hu,fun J hj ξ hξ => ?_⟩
  exact (Retail.rate_form _ _ _ hμ.1.1 hl hu J hj _).mp (bounds J hj ξ hξ)

#print axioms hypotheses_jointly_realized
#print axioms apply_four

end OWMR.Applicability
