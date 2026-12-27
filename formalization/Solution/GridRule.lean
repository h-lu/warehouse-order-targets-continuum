module

public import Solution.ReadEntry

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable {R : Retail} {L : ℕ+} {z : Seed} {h : ℝ} {C : R.Control L} {J N T k t : ℕ}
  {ξ : R.Stock L} {π : R.Policy L z} {ω : z.Ω × (ℕ → R.Vec)}
  {F : R.State L → (ℕ → R.Vec) → R.Process L}
  {s : R.State L} {a : R.Action}

open scoped Classical

def idleAction (R : Retail) (s : R.State L) : R.Action := (s.1,R.back s)

def lowReset (R : Retail) (s : R.State L) : R.Action := ((R.reset s).1,-R.LA L)

theorem lowReset_spec (hs : R.Reduced s) (hp : -R.LA L ≤ R.back s) :
    R.Allowed s (R.lowReset s) ∧ (∑ i, (R.lowReset s).1 i) = max (R.front s) 0 := by
  have hu := R.topUp_spec hs hs.2
  have he : (R.lowReset s).1 = R.topUp s 0 := by
    simp only [lowReset,reset,refill,show (fun i => min ((0:R.Vec) i) (s.1 i)) = 0
      from funext fun i => min_eq_left (hs.2 i)]
  have ht : (∑ i, (R.lowReset s).1 i) = max (R.front s) 0 := by
    rw [he]
    simpa [max_comm] using hu.2.2
  exact ⟨⟨⟨⟨(le_max_left _ _).trans_eq ht.symm,hp⟩,he.symm ▸ hu.2.1⟩,he.symm ▸ hu.1⟩,ht⟩

namespace Control
variable (C)

/-- The full test includes skips and works on inconsistent histories as well. -/
def listed (J : ℕ) (s : R.State L) (a : R.Action) : Prop :=
  R.Capped s a ∧ (0 < R.order s a → a.2 ∈ C.grid J)

theorem listed_idle (J : ℕ) (hs : R.PhysicalState s) : C.listed J s (R.idleAction s) :=
  ⟨⟨⟨hs.1,le_rfl⟩,le_rfl⟩,fun h => False.elim (by simp [order,idleAction] at h)⟩

theorem listed_low (hj : 2 ≤ J) (hs : R.Reduced s) (hp : -R.LA L ≤ R.back s) :
    C.listed J s (R.lowReset s) :=
  ⟨(lowReset_spec hs hp).1.1,fun _ => Ready.low_point C hj⟩

theorem measurable_listed (J : ℕ) :
    MeasurableSet {x : R.Pair L | C.listed J x.1 x.2} := by
  simp only [listed,imp_iff_not_or,ofPred_and,ofPred_or]
  exact (R.closed_capped L).measurableSet.inter
    ((measurableSet_lt measurable_const R.cont_order.measurable).compl.union
      ((C.grid J).measurableSet.preimage measurable_snd.snd))

def checked (J : ℕ) (s : R.State L) (a : R.Action) : R.Action :=
  if C.listed J s a then a else R.idleAction s

theorem check_eq (ha : C.listed J s a) : C.checked J s a = a := ite_eq_left ha

theorem check_safe (J : ℕ) (a : R.Action) (hs : R.PhysicalState s) :
    C.listed J s (C.checked J s a) := by
  unfold checked
  split
  · assumption
  · exact C.listed_idle J hs

theorem measurable_checked (J : ℕ) :
    Measurable (fun x : R.Pair L => C.checked J x.1 x.2) :=
  Measurable.ite (C.measurable_listed J) measurable_snd
    (measurable_fst.fst.prodMk (R.cont_back.measurable.comp measurable_fst))

def request (h : ℝ) (J : ℕ) (H : R.StockHistory L t) : R.Action :=
  if R.begun h ((L:ℕ)+1) H then R.resumeAction h (C.rounded J) H
  else if R.begun h 0 H then R.lowReset (R.project h H.1)
  else R.idleAction (R.project h H.1)

theorem measurable_request (h : ℝ) (A : R.AdaptedPath (C.rounded J)) (t : ℕ) :
    Measurable (C.request (t := t) h J) := by
  have hp : Measurable (fun H : R.StockHistory L t => R.project h H.1) :=
    (R.cont_project h).measurable.comp measurable_fst
  exact Measurable.ite (R.measurable_begun h _) (A.resume_meas h t)
    (Measurable.ite (R.measurable_begun h _) ((R.measurable_reset.comp hp).fst.prodMk measurable_const)
      (hp.fst.prodMk (R.cont_back.measurable.comp hp)))

def gridRule (h : ℝ) (A : R.AdaptedPath (C.rounded J)) : R.Policy L z :=
  ⟨fun _ y => let s := R.project h y.2.1
    R.decode s (C.checked J s (C.request h J y.2)),fun t => by
      have hp : Measurable (fun y : z.Ω × R.StockHistory L t => R.project h y.2.1) :=
        (R.cont_project h).measurable.comp measurable_snd.fst
      exact R.cont_decode.measurable.comp (hp.prodMk ((C.measurable_checked J).comp
        (hp.prodMk ((C.measurable_request h A t).comp measurable_snd))))⟩

theorem grid_safe (h : ℝ) (A : R.AdaptedPath (C.rounded J)) :
    R.Safe (C.levels h J) (C.gridRule (z := z) h A) := by
  intro t w H hv
  let a := C.checked J (R.project h H.1) (C.request h J H)
  have ha : C.listed J (R.project h H.1) a := C.check_safe _ _ (R.physical_project h hv)
  refine ⟨(R.feasible_decode h H.1 a).mpr ha.1,fun ho => ?_⟩
  exact Finset.mem_image.mpr ⟨a.2,ha.2 ho,
    show R.U h - a.2 = R.E H.1 + (R.back (R.project h H.1) - a.2) by rw [R.project_back]; ring⟩

end Control
end OWMR.Retail
