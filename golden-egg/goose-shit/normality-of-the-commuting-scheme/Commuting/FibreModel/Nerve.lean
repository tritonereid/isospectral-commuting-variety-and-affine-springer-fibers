import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators

/-! Augmented Čech cochains of a finite cover. A subset S of the
linearly ordered index set labels the intersection of the opens in
S, with the empty subset labelling the whole space. Encode every
degree at once, filtering by the cardinality of S when necessary. -/
namespace Commuting.FibreModel
open Finset
noncomputable section
universe u v w

/-- The modules on the finite intersections and their restrictions. -/
structure Nerve (R : Type u) (I : Type v) [CommRing R] where
  M : Finset I → Type w
  [group : ∀ s, AddCommGroup (M s)]
  [module : ∀ s, Module R (M s)]
  res : ∀ (s t : Finset I), s ⊆ t → M s →ₗ[R] M t
  identity : ∀ s x, res s s (Subset.refl s) x = x
  comp : ∀ s t u (h : s ⊆ t) (g : t ⊆ u) x,
    res t u g (res s t h x) = res s u (h.trans g) x

attribute [instance] Nerve.group Nerve.module

namespace Nerve
variable {R : Type u} [CommRing R] {I : Type v} [LinearOrder I]
    (P : Nerve.{u,v,w} R I)

/-- The usual sign (-1) to the position in the sorted subset. -/
def sign (R : Type u) [CommRing R] (s : Finset I) (i : I) : R :=
  (-1 : R) ^ (s.filter (· < i)).card

theorem sign_square (s : Finset I) (i : I) : sign R s i * sign R s i = 1 := by
  rw [sign,← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem sign_erase_right (s : Finset I) {i j : I} (h : i < j) :
    sign R (s.erase j) i = sign R s i := by
  have e : ((s.erase j).filter (· < i)) = s.filter (· < i) := by
    ext a
    simp only [mem_filter,mem_erase]
    exact ⟨fun w => ⟨w.1.2,w.2⟩,fun ⟨ha,g⟩ => ⟨⟨(g.trans h).ne,ha⟩,g⟩⟩
  rw [sign,e]
  rfl

theorem sign_erase_left (s : Finset I) {i j : I} (h : i < j) (hi : i ∈ s) :
    sign R s j = -sign R (s.erase i) j := by
  have e : s.filter (· < j) = insert i ((s.erase i).filter (· < j)) := by
    ext a
    by_cases ha : a = i
    · subst a
      simp [hi,h]
    simp [ha]
  rw [sign,sign,e,card_insert_of_notMem (by simp),pow_succ,mul_neg_one]

theorem sign_swap (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    sign R s i * sign R (s.erase i) j = -(sign R s j * sign R (s.erase j) i) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [sign_erase_right _ h,sign_erase_left _ h hi,neg_mul,neg_neg,mul_comm]
  · rw [sign_erase_right _ h,sign_erase_left _ h hj,neg_mul,mul_comm]

abbrev Sections := ∀ s, P.M s

omit [LinearOrder I] in
theorem res_eq (x : P.Sections) {s t u : Finset I} {h : s ⊆ u} {g : t ⊆ u} (e : s = t) :
    P.res s u h (x s) = P.res t u g (x t) := by subst t; rfl

def part (i : I) : P.Sections →ₗ[R] P.Sections where
  toFun x s := if h : i ∈ s then
    sign R s i • P.res (s.erase i) s (erase_subset i s) (x (s.erase i)) else 0
  map_add' x y := funext fun s => by
    by_cases h : i ∈ s
    · simp [h,smul_add]
    simp [h]
  map_smul' a x := funext fun s => by
    by_cases h : i ∈ s
    · simp [h,smul_comm (sign R s i) a]
    simp [h]

theorem part_mem (x : P.Sections) {s : Finset I} {i : I} (h : i ∈ s) :
    P.part i x s = sign R s i • P.res (s.erase i) s (erase_subset i s) (x (s.erase i)) :=
  if_pos h

theorem part_notMem (x : P.Sections) {s : Finset I} {i : I} (h : i ∉ s) :
    P.part i x s = 0 := if_neg h

theorem part_square (i : I) (x : P.Sections) : P.part i (P.part i x) = 0 := by
  funext s
  by_cases hi : i ∈ s
  · rw [part_mem _ _ hi,part_notMem _ _ (notMem_erase _ _),map_zero,smul_zero]
    rfl
  exact part_notMem _ _ hi

theorem part_anti (i j : I) (x : P.Sections) :
    P.part i (P.part j x) = - P.part j (P.part i x) := by
  by_cases e : i = j
  · subst j
    rw [part_square,neg_zero]
  funext s
  rw [Pi.neg_apply]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · rw [part_mem _ _ hi,part_mem _ _ (mem_erase.mpr ⟨Ne.symm e,hj⟩),part_mem _ _ hj,
        part_mem _ _ (mem_erase.mpr ⟨e,hi⟩),map_smul,map_smul,smul_smul,smul_smul,
        sign_swap s hi hj e,neg_smul,P.comp,P.comp]
      exact congrArg (fun w => -(_ • w)) (P.res_eq x erase_right_comm)
    · rw [part_notMem _ _ hj,part_mem _ _ hi,part_notMem _ _
        (fun h => hj (mem_of_mem_erase h)),map_zero,smul_zero,neg_zero]
  · rw [part_notMem _ _ hi]
    by_cases hj : j ∈ s
    · rw [part_mem _ _ hj,part_notMem _ _ (fun h => hi (mem_of_mem_erase h)),map_zero,smul_zero,
        neg_zero]
    rw [part_notMem _ _ hj,neg_zero]

variable [Fintype I]

def boundary : P.Sections →ₗ[R] P.Sections := ∑ i, P.part i

theorem boundary_apply (x : P.Sections) : P.boundary x = ∑ i, P.part i x :=
  LinearMap.sum_apply _ _ _

theorem boundary_square (x : P.Sections) : P.boundary (P.boundary x) = 0 := by
  suffices ∀ s : Finset I, (∑ i ∈ s, P.part i) ((∑ i ∈ s, P.part i) x) = 0 from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_insert h,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
      part_square,ih,add_zero,zero_add,LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
    simp_rw [P.part_anti i]
    rw [sum_neg_distrib,neg_add_cancel]

end Nerve
end
end Commuting.FibreModel
