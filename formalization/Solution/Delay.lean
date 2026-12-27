module

public import Solution.CausalChange

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OWMR.Retail

variable (R : Retail) {L : ℕ+}

@[fun_prop] theorem cont_floor : Continuous (R.floorP (L := L)) :=
  R.cont_back.min continuous_const

def excess (x : R.Pair L) : ℝ := max (R.floorP x.1 - x.2.2) 0

@[fun_prop] theorem cont_excess : Continuous (R.excess (L := L)) :=
  ((R.cont_floor.comp continuous_fst).sub continuous_snd.snd).max continuous_const

theorem excess_rule {s : R.State L} {a : R.Action} (ha : R.Allowed s a) :
    R.CompactChoice s (a.1,a.2 + R.excess (s,a)) := by
  have he : a.2 + R.excess (s,a) = max (R.floorP s) a.2 := by
    simp [excess,add_max]
  exact ⟨⟨⟨⟨ha.1.1.1,he.le.trans (max_le (min_le_left _ _) ha.1.1.2)⟩,ha.1.2⟩,ha.2⟩,
    (le_max_left _ _).trans he.ge⟩

def delay (t : ℕ) (u : R.Process L) : R.Process L :=
  fun j =>
    let x := (u j).1
    let d := R.excess (u t).1
    (((x.1.1,fun i => x.1.2 i + if t < j ∧ j + i.val = t + (L:ℕ) then d else 0),
      (x.2.1,x.2.2 + if j = t then d else 0)),(u j).2)

@[fun_prop] theorem cont_delay (t : ℕ) : Continuous (R.delay (L := L) t) := by
  unfold delay
  apply continuous_pi
  intro j
  refine Continuous.prodMk (Continuous.prodMk (Continuous.prodMk (by fun_prop)
    (continuous_pi fun i => ?_)) (Continuous.prodMk (by fun_prop) ?_)) (by fun_prop)
  · split <;> fun_prop
  · split <;> fun_prop

theorem past_delay (t : ℕ) : R.PastMap (R.delay (L := L) t) := by
  intro j u v hv
  have hj : (u j).1 = (v j).1 := congrArg Prod.snd hv
  rcases lt_trichotomy t j with ht | ht | ht
  · have h : u t = v t := congrFun (congrArg Prod.fst hv) ⟨t,ht⟩
    simp only [delay,h,hj]
  · subst t
    simp only [delay,hj]
  · simp [delay,hj,ht.ne,ht.not_gt]

theorem delay_eq (u : R.Process L) {t j : ℕ} (hj : j < t ∨ t+(L : ℕ) < j) :
    (R.delay t u j).1 = (u j).1 := by
  have h : ∀ i : Fin L, ¬ (t < j ∧ j + i.val = t + (L:ℕ)) := by intros; omega
  simp [delay,h, show j ≠ t by omega]

theorem delay_state (u : R.Process L) (t : ℕ) :
    (R.delay t u t).1.1 = (u t).1.1 := by simp [delay]

theorem delay_choice (u : R.Process L) (t : ℕ) (ha : R.Allowed (u t).1.1 (u t).1.2) :
    R.CompactChoice (R.delay t u t).1.1 (R.delay t u t).1.2 := by
  rw [R.delay_state]
  simpa only [delay,↓reduceIte] using R.excess_rule ha

theorem delay_front (u : R.Process L) (t j : ℕ) :
    R.front (R.delay t u j).1.1 = R.front (u j).1.1 +
      if j = t + (L:ℕ) then R.excess (u t).1 else 0 := by
  simp only [front,delay,add_zero]
  simp only [show (t < j ∧ j = t + (L:ℕ)) ↔ j = t + (L:ℕ) by have := L.pos; omega]

theorem delay_back (u : R.Process L) (t j : ℕ) :
    R.back (R.delay t u j).1.1 = R.back (u j).1.1 +
      if j = t + 1 then R.excess (u t).1 else 0 := by
  simp only [back,delay]
  simp only [show (t < j ∧ j + ((L:ℕ)-1) = t + (L:ℕ)) ↔ j = t + 1 by have := L.pos; omega]

theorem delay_next {u : R.Process L} (t j : ℕ)
    (hs : (u (j+1)).1.1 = R.nextState (u j).1.1 (u j).1.2 (u j).2) :
    (R.delay t u (j+1)).1.1 =
    R.nextState (R.delay t u j).1.1 (R.delay t u j).1.2 (u j).2 := by
  simp only [delay,hs,nextState]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i.val + 1 < (L:ℕ)
  · have he : (t < j+1 ∧ j+1+i.val = t+(L:ℕ)) ↔
        t < j ∧ j+(i.val+1) = t+(L:ℕ) := by omega
    simp only [hi,↓reduceDIte,he]; ring
  · have he : (t < j+1 ∧ j+1+i.val = t+(L:ℕ)) ↔ j = t := by omega
    simp only [hi,↓reduceDIte,he]; ring

end OWMR.Retail
