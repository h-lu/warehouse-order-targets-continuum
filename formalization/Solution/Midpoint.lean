module

public import Solution.SavingLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {D : ℕ → R.Vec} {X Y : ℕ → R.Pair L}
  {u : R.Joint L} {Q : Measure (R.Joint L)} {h κ γ : ℝ} {C : R.Control L}
  {j t : ℕ} {e : ℕ → ℝ}

  {c B : ℝ} {N : ℕ} {S : Finset ℕ}

theorem DeferBounds.long_run (G : R.DeferBounds h κ γ c B C) (P : R.Prepared h C)
    {μ ν : Measure (R.Pair L)} (hm : R.Marginals Q μ ν) (hf : R.Reference C Q)
    (hμ : R.FiniteLaw μ) (hν : R.FiniteLaw ν)
    {d : ℝ} (hd : 0 ≤ d) (he : R.lawCost h ν = ENNReal.ofReal (C.c + d)) :
    limsup (fun n : ℕ => (∑ t ∈ Finset.range n,
      ∫ u, R.discrepancy κ u t ∂Q) / (n : ℝ)) atTop ≤ (((L:ℕ):ℝ)+2)/(2*(h*γ)) * d := by
  have hq := hm.1
  have := hq.1.1
  have hl := hq.first.stationary_opt P hm.2.1
    (hf.mono fun _ ha j => (ha j).2) (hf.mono fun _ ha => P.norm (ha 0).1.1)
  let k := (L:ℕ)+1
  let F (n : ℕ) := R.deferred (L := L) κ γ (Finset.range n)
  let y (n : ℕ) := ∫ u, R.pathSum h (F n u) (n+k) ∂Q
  let x (n : ℕ) := ∑ t ∈ Finset.range n, ∫ u, R.discrepancy κ u t ∂Q
  have hF (n : ℕ) : R.RunLaw Q (F n) := G.run hq _
  have hx (n : ℕ) : 0 ≤ x n := Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => (R.discrepancy_mem _ _ _).1
  have hy (n : ℕ) : 0 ≤ y n := integral_nonneg_of_ae ((hF n).sum_nonneg P.rate _)
  have hsave (n : ℕ) : Integrable (fun u => R.pathSum h (F n u) (n+k)) Q ∧
      y n + h*γ*x n ≤ ((n+k:ℕ):ℝ) * (C.c + d/2) := by
    obtain ⟨h₁,ha⟩ := hq.first.stationary_sum hm.2.1 P.rate hμ (n+k)
    obtain ⟨h₂,hb⟩ := hq.second.stationary_sum hm.2.2 P.rate hν (n+k)
    have hs : ∀ t ∈ Finset.range n, t+(L:ℕ)+2 ≤ n+k := by
      intro t ht
      have := Finset.mem_range.mp ht
      unfold k
      omega
    obtain ⟨hi,hu⟩ := G.expect P.rate hq hf hs h₁ h₂
    rw [ha,hb,hl,he,ENNReal.toReal_ofReal P.eqn.2.1,
      ENNReal.toReal_ofReal (add_nonneg P.eqn.2.1 hd)] at hu
    exact ⟨hi,hu.trans (le_of_eq (by ring))⟩
  have hlow := R.process_lower P.eqn.1 P.rate P.eqn.2.1 (fun n => Q.map (F n))
    (fun n => n+k) (fun n => (hF n).lawful) (tendsto_add_atTop_nat _)
  have heq (n : ℕ) : R.processCost h (Q.map (F n)) (n+k) = ENNReal.ofReal (y n) :=
    ((hF n).process_eq _ _).trans ((hF n).real_bundle P.rate (hsave n).1)
  simp_rw [heq] at hlow
  have e : (k:ℝ)+1 = ((L:ℕ):ℝ)+2 := by unfold k; push_cast; ring
  rw [← e]
  exact saving_limit (mul_pos P.rate.1 G.pos) hd hx hy hlow fun n => (hsave n).2

theorem midpoint_proof (R : Retail) : R.midpointGoal := by
  intro hd L h C H κ hκ
  obtain ⟨γ,c,B,G⟩ := H.defer_bounds hd hκ
  have hp := mul_pos H.prep.rate.1 G.pos
  exact ⟨h*γ,(((L:ℕ):ℝ)+2)/(2*(h*γ)),hp,by positivity,rfl,
    fun _ hq hf hg _ _ hi => G.saving H.prep hq hf hg hi,
    fun _ _ _ hm hf hμ hν _ hd he => G.long_run H.prep hm hf hμ hν hd he⟩

end OWMR.Retail
