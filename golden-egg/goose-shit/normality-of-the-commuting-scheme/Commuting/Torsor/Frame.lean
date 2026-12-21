import Commuting.TracePairing
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Etale.Basic

/-! A trace-dual finite system whose Casimir element maps to one.
The symmetric expansion gives the balancing identity for the separability
element without assuming freeness of the algebra. -/
namespace Commuting.Torsor
open Module
noncomputable section
variable {R S ι C : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]

structure Frame (R S ι : Type*) [CommRing R] [CommRing S] [Algebra R S] [Fintype ι] where
  u : ι → S
  v : ι → S
  tr : S →ₗ[R] R
  left : ∀ x, ∑ i, tr (v i * x) • u i = x
  right : ∀ x, ∑ i, tr (u i * x) • v i = x
  unit : ∑ i, u i * v i = 1

namespace Frame
variable (P : Frame R S ι)

def coordinates : S →ₗ[R] (ι → R) :=
  LinearMap.pi fun i => TracePairing.pair P.tr (P.v i)

def combine : (ι → R) →ₗ[R] S := Fintype.linearCombination R P.u

theorem inverse : P.combine.comp P.coordinates = LinearMap.id := LinearMap.ext P.left

include P in
theorem projective : Module.Projective R S :=
  Module.Projective.of_split P.coordinates P.combine P.inverse

include P in
theorem finite : Module.Finite R S :=
  Module.Finite.of_surjective P.combine (fun x => ⟨P.coordinates x,P.left x⟩)

theorem perfect : Function.Bijective (TracePairing.pair P.tr) := by
  constructor
  · intro x y h
    have he (i) : P.tr (P.v i * x) = P.tr (P.v i * y) := by
      rw [mul_comm,mul_comm (P.v i)]
      exact DFunLike.congr_fun h (P.v i)
    calc
      x = _ := (P.left x).symm
      _ = y := by simp_rw [he]; exact P.left y
  · intro f
    refine ⟨∑ i, f (P.u i) • P.v i,LinearMap.ext fun x => ?_⟩
    change P.tr ((∑ i, f (P.u i) • P.v i) * x) = f x
    conv_rhs => rw [← P.left x,map_sum]
    rw [Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

variable [AddCommMonoid C] [Module R C]

theorem balance (B : S →ₗ[R] S →ₗ[R] C) (x : S) :
    (∑ i, B (P.u i * x) (P.v i)) = ∑ i, B (P.u i) (P.v i * x) := by
  calc
    _ = ∑ i, ∑ j, P.tr (P.v j * (P.u i * x)) • B (P.u j) (P.v i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← P.left (P.u i * x),map_sum,LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul,LinearMap.smul_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs => rw [← P.right (P.v j * x),map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm (P.v j),map_smul]

end Frame
end
end Commuting.Torsor
