module

public import Solution.Timing

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail


theorem continuous_snoc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {f : X → Fin n → Y} {g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Fin.snoc (α := fun _ => Y) (f x) (g x)) := by
  apply continuous_pi
  intro j
  induction j using Fin.lastCases with
  | last => simpa using hg
  | cast j => simpa using! (continuous_apply j).comp hf

theorem measurable_snoc {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {f : X → Fin n → Y} {g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => Fin.snoc (α := fun _ => Y) (f x) (g x)) := by
  refine Measurable.of_eval fun j => ?_
  induction j using Fin.lastCases with
  | last => simpa using hg
  | cast j => simpa using! (measurable_pi_apply j).comp hf

theorem continuous_due {X : Type} [TopologicalSpace X] {l : ℕ+}
    {f : X → Pipe l} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => due (l := l) (f x) (g x)) :=
  (continuous_apply 0).comp (continuous_snoc hf hg)

theorem continuous_advance {X : Type} [TopologicalSpace X] {l : ℕ+}
    {f : X → Pipe l} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => advance (l := l) (f x) (g x)) :=
  continuous_pi fun j => (continuous_apply j.succ).comp (continuous_snoc hf hg)

variable (R : Retail) {L : ℕ+}

@[fun_prop] theorem cont_x : Continuous (R.x (L := L)) := by unfold x; fun_prop

@[fun_prop] theorem cont_E : Continuous (R.E (L := L)) := by unfold E; fun_prop

@[fun_prop] theorem cont_y : Continuous (fun a : R.Stock L × R.Flow => R.y a.1 a.2) := by
  unfold y
  fun_prop

@[fun_prop] theorem cont_W : Continuous (fun a : R.Stock L × R.Flow => R.W a.1 a.2) := by
  unfold W
  fun_prop

@[fun_prop] theorem cont_step :
    Continuous (fun a : (R.Stock L × R.Flow) × R.Vec => R.step a.1.1 a.1.2 a.2) := by
  unfold step
  refine Continuous.prodMk (Continuous.add ?_ (continuous_due (by fun_prop) (by fun_prop)))
    (Continuous.prodMk (continuous_pi fun i =>
      Continuous.add (by fun_prop) (continuous_due (by fun_prop) (by fun_prop)))
      (Continuous.prodMk (continuous_advance (by fun_prop) (by fun_prop))
        (continuous_pi fun i => continuous_advance (by fun_prop) (by fun_prop))))
  unfold W
  fun_prop

@[fun_prop] theorem cont_charge (h : ℝ) :
    Continuous (fun a : (R.Stock L × R.Flow) × R.Vec => R.charge h a.1.1 a.1.2 a.2) := by
  unfold charge W
  fun_prop

@[fun_prop] theorem cont_shifted (h : ℝ) :
    Continuous (fun a : R.Stock L × R.Flow => R.shifted h a.1 a.2) := by
  unfold shifted W y
  fun_prop

@[fun_prop] theorem cont_front : Continuous (R.front (L := L)) := by unfold front; fun_prop
@[fun_prop] theorem cont_back : Continuous (R.back (L := L)) := by unfold back; fun_prop

@[fun_prop] theorem cont_project (h : ℝ) : Continuous (R.project (L := L) h) := by
  unfold project
  dsimp only
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun j => Continuous.sub
    (by fun_prop) (continuous_finsetSum _ fun k _ => ?_))
  split_ifs <;> fun_prop

@[fun_prop] theorem cont_liftState (h : ℝ) : Continuous (R.liftState (L := L) h) := by
  unfold liftState
  fun_prop

@[fun_prop] theorem cont_order : Continuous (fun s : R.Pair L => R.order s.1 s.2) := by
  unfold order
  fun_prop

@[fun_prop] theorem cont_decode : Continuous (fun s : R.Pair L => R.decode s.1 s.2) := by
  unfold decode order
  fun_prop

@[fun_prop] theorem cont_encode (h : ℝ) :
    Continuous (fun a : R.Stock L × R.Flow => R.encode h a.1 a.2) := by
  unfold encode
  fun_prop

@[fun_prop] theorem cont_cost (h : ℝ) :
    Continuous (fun sa : R.Pair L => R.cost h sa.1 sa.2) := by
  unfold cost allocationCost
  fun_prop

@[fun_prop] theorem cont_nextState :
    Continuous (fun a : R.Pair L × R.Vec => R.nextState a.1.1 a.1.2 a.2) := by
  unfold nextState
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun j => ?_)
  split_ifs <;> fun_prop

end OWMR.Retail
