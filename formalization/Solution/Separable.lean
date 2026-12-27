module

public import Solution.PieceMin

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail)

theorem separability_proof : R.separabilityGoal := by
  intro L h r e H
  dsimp only
  intro c V G
  have S := H.detailed G
  obtain ⟨l,E⟩ := H.splitting S
  refine ⟨fun ζ => l ζ 0,l,⟨H.zero_cont S E,H.correction_cont S.cont,fun ζ hζ =>
    ⟨fun v hv => ⟨H.expectation_int S.cont hζ hv,S.sum _ hζ hv⟩,fun i =>
      ⟨H.correction_convex S.toCapShape hζ i,H.correction_anti S.toCapShape hζ i,
        fun _ => S.flat hζ i,H.individual S hζ (E _ hζ 0) i⟩⟩,
    fun _ w hw hj i _ => S.vanish ⟨w,hw,hj,rfl⟩ i⟩,H.split_cont S E,H.M_cont S E,?_⟩
  intro ζ hζ
  have P := E _ hζ
  refine ⟨H.M_convex S hζ,
    fun b => ⟨⟨_,(P b).min⟩,fun v hv ht => (P b).eq.ge.trans ((P b).least v hv ht)⟩,
    fun b hb => ⟨(P b).min,fun w hw => H.open_unique S hζ hb.2 ((P b).other hw) (P b),
      H.open_mono S hζ hb.1 hb.2 (P 0) (P b),(P b).bound S H.rate H.nonneg hζ,
      H.open_sum S hζ hb (P 0) (P b)⟩,fun i => ⟨fun x _ y hy hxy =>
        H.open_mono S hζ hxy hy.2 (P x) (P y) i,?_⟩,
    fun _ hs hz hb _ hv => H.slack_min S hζ G hs hz hb.le hv (H.individual S hζ (P 0))⟩
  intro x hx y hy
  rcases le_total x y with hxy|hxy
  · exact H.open_lip S hζ hx hy (P x) (P y) hxy i
  · rw [abs_sub_comm,abs_sub_comm x]
    exact H.open_lip S hζ hy hx (P y) (P x) hxy i

end OWMR.Retail
