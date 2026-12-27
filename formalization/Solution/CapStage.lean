module

public import Solution.CapObjective

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {h a β e r b : ℝ} {V U : R.State L → ℝ}
  {ζ : Tail L} {v w : R.Vec} {s t : R.State L}

namespace FStep
variable (A : R.FStep h a β U V)
include A

theorem scaled : R.FStep h a 1 U (β • V) := by
  have he (s : R.State L) (v : R.Vec) :
      R.dp h 1 (β • V) s (v,a) = R.dp h β V s (v,a) := by
    simp [dp,integral_const_mul]
  exact ⟨continuousOn_const.mul A.cont,fun _ hs _ hv => (A.le _ hs _ hv).trans_eq (he _ _).symm,
    fun _ hs => (A.eq _ hs).imp fun _ hv => ⟨hv.1,hv.2.trans (he _ _).symm⟩⟩

omit A
variable (P : R.FStep h a 1 U V)
include P

theorem charge (hs : s ∈ R.fixedSet L a) (hv : R.Allowed s (v,a)) :
    U s ≤ R.refCost h - h*R.front s + R.fixedJ h a V (R.tail s) v := by
  rw [← R.fixed_objective,← R.dp_one]
  exact P.le _ hs _ hv

theorem optimal (hs : s ∈ R.fixedSet L a) :
    ∃ v, R.Allowed s (v,a) ∧
      U s = R.refCost h - h*R.front s + R.fixedJ h a V (R.tail s) v := by
  obtain ⟨v,hv,he⟩ := P.eq _ hs
  exact ⟨v,hv,he.trans ((R.dp_one _ _ _ _).trans (R.fixed_objective _ _ _ _ _))⟩

theorem attains (hs : s ∈ R.fixedSet L a) (hv : R.Allowed s (v,a))
    (hm : ∀ w, R.Allowed s (w,a) →
      R.fixedJ h a V (R.tail s) v ≤ R.fixedJ h a V (R.tail s) w) :
    U s = R.refCost h - h*R.front s + R.fixedJ h a V (R.tail s) v := by
  obtain ⟨w,hw,he⟩ := P.optimal hs
  exact le_antisymm (P.charge hs hv) ((add_le_add_right (hm w hw) _).trans_eq he.symm)

theorem clipped_le (S : R.Detailed a e V) (hh : h ∈ R.rates) (he : 0 ≤ e)
    (hs : s ∈ R.fixedSet L a) (ht : t ∈ R.fixedSet L a)
    (hζ : R.tail t ∈ R.generated L a) (hp : s.2 = t.2)
    (hl : ∀ i, min (max (R.front t) e) (t.1 i) ≤ s.1 i) : U s ≤ U t := by
  obtain ⟨v,hv,heq⟩ := P.optimal ht
  have hb := S.component_bound hh hζ he (b := R.front t) hv.2 (fun w hw hwv h' =>
    le_of_add_le_add_left (heq.ge.trans
      (P.charge ht ⟨⟨⟨h',ht.2.1⟩,hwv.trans hv.1.2⟩,hw⟩)))
  have ha : R.Allowed s (v,a) :=
    ⟨⟨⟨(show R.front s = R.front t from congrFun hp _).le.trans hv.1.1.1,hs.2.1⟩,
      fun i => (le_min (hb i) (hv.1.2 i)).trans (hl i)⟩,hv.2⟩
  have hu := P.charge hs ha
  rw [show R.front s = R.front t from congrFun hp _,
    show R.tail s = R.tail t from funext fun _ => congrFun hp _,← heq] at hu
  exact hu

end FStep

theorem SmallOffset.static_le (H : R.SmallOffset L h r e) (hb : b ≤ R.d + e) :
    R.Split h b (R.staticSplit h b) := by
  rcases le_or_gt b 0 with ht|ht
  · have hu := R.U_strict.monotoneOn R.price_low (R.price_of_rate H.rate)
      (show -R.Pmin ≤ h by linarith [R.Pmin_pos,H.rate.1])
    rw [← R.static_eq (show R.U (-R.Pmin) ≤ R.U h - max b 0 by simpa [ht] using hu)]
    exact R.greedy_split H.rate b
  · exact H.static ⟨ht,hb⟩

theorem SmallOffset.free_static (H : R.SmallOffset L h r e) (S : R.Detailed (R.edge L + e) e V)
    (hζ : ζ ∈ R.generated L (R.edge L + e)) (hb : b ≤ R.d + e)
    (hz : r ≤ b ∨ R.Dormant (R.edge L + e) e ζ) (hv : 0 ≤ v) (ht : b ≤ ∑ i, v i) :
    R.fixedJ h (R.edge L + e) V ζ (R.staticSplit h b) ≤ R.fixedJ h (R.edge L + e) V ζ v := by
  have hs := H.static_le hb
  have h₁ := hs.2.2.trans_le (R.m_le H.rate ht)
  unfold allocationCost at h₁
  rw [S.sum _ hζ hs.1,S.sum _ hζ hv]
  apply add_le_add_right
  simp only [piece,Finset.sum_add_distrib]
  refine add_le_add (by linarith) (Finset.sum_le_sum ?_)
  intro i _
  have hd := H.correction_anti S.toCapShape hζ i
  rcases hz with hl|hd'
  · rw [S.flat hζ _ (H.large ⟨hl,hb⟩ i).1.le]
    rcases le_total e (v i) with h|h
    · rw [S.flat hζ _ h]
    · exact (S.flat hζ i le_rfl).ge.trans (hd (hv i) H.nonneg h)
  · rw [S.vanish hd' _ (hs.1 i),S.vanish hd' _ (hv i)]

end OWMR.Retail
