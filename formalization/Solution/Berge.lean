module

public import Solution.BellmanContinuity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+} {F : R.Pair L → ℝ} {s : R.State L}

def minAt (F : R.Pair L → ℝ) (s : R.State L) :=
  sInf {r | ∃ a, R.CompactChoice s a ∧ F (s,a) = r}

theorem minAt_eq {a} (ha : R.CompactChoice s a)
    (he : ∀ b, R.CompactChoice s b → F (s,a) ≤ F (s,b)) :
    R.minAt F s = F (s,a) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨a,ha,rfl⟩,?_⟩
  rintro r ⟨b,hb,rfl⟩
  exact he b hb

theorem minAt_spec (hf : LowerSemicontinuousOn F (R.restricted L)) (hs : R.Reduced s) :
    (∀ b, R.CompactChoice s b → R.minAt F s ≤ F (s,b)) ∧
    ∃ a, R.CompactChoice s a ∧ R.minAt F s = F (s,a) := by
  obtain ⟨a,ha,hb⟩ := (R.regular_choice hf).minimum (s := s) ⟨_,hs,R.no_action hs⟩
  have he := R.minAt_eq (F := F) ha.2 (fun b h => hb b ⟨hs,h⟩)
  exact ⟨fun b h => he.le.trans (hb b ⟨hs,h⟩),a,ha.2,he⟩

theorem continuous_minAt (hf : ContinuousOn F (R.restricted L)) :
    ContinuousOn (R.minAt F) {s | R.Reduced s} := by
  have H := R.regular_choice hf.lowerSemicontinuousOn
  refine by_sequences fun s hs x hx hl => tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have hc := H.projection (H.level b) inter_subset_left
    have hm : s ∈ {s | ∃ a, (s,a) ∈ R.restricted L ∩ F ⁻¹' Iic b}ᶜ := by
      rintro ⟨a,ha,hb'⟩
      exact hb.not_ge (((R.minAt_spec H.lsc hs).1 a ha.2).trans hb')
    filter_upwards [hl.eventually (hc.isOpen_compl.eventually_mem hm)] with n hn
    obtain ⟨a,ha,he⟩ := (R.minAt_spec H.lsc (hx n)).2
    exact lt_of_not_ge fun ht => hn ⟨a,⟨hx n,ha⟩,he.ge.trans ht⟩
  · obtain ⟨a,ha,he⟩ := (R.minAt_spec H.lsc hs).2
    obtain ⟨u,hu,ht⟩ := (R.compactChoice_proof L).2.2 s hs |>.2.2 a ha x hx hl
    have hu' := along hf (s := (s,a)) ⟨hs,ha⟩ (x := fun n => (x n,u n))
      (fun n => ⟨hx n,hu n⟩) (hl.prodMk_nhds ht)
    rw [he] at hb
    filter_upwards [hu'.eventually_lt tendsto_const_nhds hb] with n hn
    exact lt_of_le_of_lt ((R.minAt_spec H.lsc (hx n)).1 _ (hu n)) hn

def iter (h β : ℝ) : ℕ → R.State L → ℝ
  | 0 => fun _ => 0
  | n+1 => R.minAt (fun x : R.Pair L => R.dp h β (iter h β n) x.1 x.2)

theorem iter_cont (h β : ℝ) (n : ℕ) :
    ContinuousOn (R.iter (L := L) h β n) {s | R.Reduced s} := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact R.continuous_minAt ((R.dp_continuous h β ih).mono R.restricted_sub)

theorem iter_spec (h β : ℝ) (n : ℕ) (hs : R.Reduced s) :
    (∀ b, R.CompactChoice s b → R.iter h β (n+1) s ≤ R.dp h β (R.iter h β n) s b) ∧
    ∃ a, R.CompactChoice s a ∧ R.iter h β (n+1) s = R.dp h β (R.iter h β n) s a :=
  R.minAt_spec (((R.dp_continuous h β (R.iter_cont h β n)).mono
    R.restricted_sub).lowerSemicontinuousOn) hs

theorem iter_policy (L : ℕ+) (h β : ℝ) (n : ℕ) :
    ∃ f : R.State L → R.Action, Measurable f ∧ ∀ s, R.Reduced s →
      R.CompactChoice s (f s) ∧ R.iter h β (n+1) s = R.dp h β (R.iter h β n) s (f s) := by
  obtain ⟨f,hf,he⟩ := R.measurable_choice (L := L)
    (((R.dp_continuous h β (R.iter_cont h β n)).mono R.restricted_sub).lowerSemicontinuousOn)
  exact ⟨f,hf,fun s hs => ⟨(he s hs).1,R.minAt_eq (F := fun x : R.Pair L => R.dp h β (R.iter h β n) x.1 x.2) (he s hs).1 (he s hs).2⟩⟩

end OWMR.Retail
