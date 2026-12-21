import Commuting.FibreModel.Degrees

/-! Maps of normalized Čech rows and the augmentation term. -/
namespace Commuting.FibreModel.Nerve
open Finset
noncomputable section
universe u v w w'
variable {R : Type u} [CommRing R] {I : Type v}
    (P : Nerve.{u,v,w} R I) (Q : Nerve.{u,v,w'} R I)

def emptyFace (I : Type v) : Faces I 0 := ⟨∅,by simp⟩

instance uniqueEmpty (I : Type v) : Unique (Faces I 0) where
  default := emptyFace I
  uniq x := Subtype.ext (Finset.card_eq_zero.mp (by exact_mod_cast x.property))

def zeroth : P.M ∅ ≃ₗ[R] P.Cochains 0 :=
  (LinearEquiv.piUnique R (fun s : Faces I 0 => P.M s.val)).symm

theorem zeroth_symm (x : P.Cochains 0) : P.zeroth.symm x = x (emptyFace I) := rfl

theorem zeroth_empty (x : P.M ∅) : P.zeroth x (emptyFace I) = x :=
  P.zeroth.symm_apply_apply _

/-- A map compatible with all restrictions. -/
structure Map where
  leg : ∀ s, P.M s →ₗ[R] Q.M s
  comm : ∀ s t (h : s ⊆ t) x, leg t (P.res s t h x) = Q.res s t h (leg s x)

namespace Map
variable {P Q} (f : Map P Q)

def cochains (n : ℤ) : P.Cochains n →ₗ[R] Q.Cochains n :=
  LinearMap.pi fun s => (f.leg s.val).comp (LinearMap.proj s)

theorem cochains_apply (n : ℤ) (x : P.Cochains n) (s : Faces I n) :
    f.cochains n x s = f.leg s.val (x s) := rfl

theorem zeroth_comm (x : P.M ∅) :
    f.cochains 0 (P.zeroth x) = Q.zeroth (f.leg ∅ x) := by
  apply Q.zeroth.symm.injective
  rw [LinearEquiv.symm_apply_apply,zeroth_symm,cochains_apply,zeroth_empty]
  rfl

theorem put_comm (n : ℤ) (x : P.Cochains n) (s : Finset I) :
    f.leg s (P.put n x s) = Q.put n (f.cochains n x) s := by
  by_cases h : (s.card : ℤ) = n
  · change f.leg s (if h' : (s.card : ℤ) = n then x ⟨s,h'⟩ else 0) =
      (if h' : (s.card : ℤ) = n then f.cochains n x ⟨s,h'⟩ else 0)
    rw [dif_pos h,dif_pos h]
    rfl
  · rw [put_off _ _ _ h,put_off _ _ _ h,map_zero]

variable [LinearOrder I] [Fintype I]

theorem delta_comm (n m : ℤ) (x : P.Cochains n) :
    f.cochains m (P.delta n m x) = Q.delta n m (f.cochains n x) := by
  funext s
  rw [cochains_apply,delta_apply,delta_apply,boundary_apply,boundary_apply,
    Finset.sum_apply,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s.val
  · rw [part_mem _ _ h,part_mem _ _ h,map_smul,f.comm,put_comm]
  rw [part_notMem _ _ h,part_notMem _ _ h,map_zero]

end Map
end
end Commuting.FibreModel.Nerve
