import Commuting.FiniteNormalization
import Commuting.FiniteProjection
import Commuting.ReducedNormalization

namespace Commuting
noncomputable section
namespace Ginzburg
variable {A B W : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group W] [Fintype W]
    (σ : W →* (B ≃ₐ[A] B))

/-- The affine module of the pushforward in Gi 1.5.1(i).
The target is represented by its isomorphic copy inside B. -/
theorem push_cm [Module.Finite A B] (hu : IsUnit (Fintype.card W : invariants σ))
    (cm : CohenMacaulay B) :
    Module.Finite (invariants σ) B ∧ FullDepth (invariants σ) B ∧
      CohenMacaulay (invariants σ) := by
  obtain ⟨p,hp⟩ := fixed_retract σ hu
  letI := cm.1
  letI := noetherian_of_split p hp
  letI := integral_fixed σ
  letI := goingDown_fixed σ
  exact ⟨Module.Finite.of_restrictScalars_finite A _ _,Depth.pushforward cm,fixed_cm σ hu cm⟩
end Ginzburg

namespace OrbitData
variable {k L ι G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G) {W : Type*} [Group W] [Fintype W]
    (S : Reparam P W) (restriction : P.Chevalley e S)

include restriction in
theorem finiteType_image : Algebra.FiniteType k (P.imageRing e) := by
  letI : Algebra (Coord e) (P.imageRing e) := (P.projection e).toAlgebra
  letI : Module.Finite (Coord e) (P.imageRing e) := P.finite_projection e S restriction
  letI : IsScalarTower k (Coord e) (P.imageRing e) := IsScalarTower.of_algebraMap_eq
    (R := k) (S := Coord e) (A := P.imageRing e) (fun s => (P.projection_constant e s).symm)
  exact Algebra.FiniteType.trans (R := k) (S := Coord e) (A := P.imageRing e) inferInstance inferInstance

variable [CharZero k] [IsDomain (P.imageRing e)]

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000
include restriction in
theorem finite_normalization : Module.Finite (P.imageRing e) (P.normalized e) := by
  letI := P.finiteType_image e S restriction
  exact Normalize.finite k _

attribute [local instance] reducedAction

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Gi 1.5.1(i), finite CM module part, over the fixed ring that
`reduced151` identifies with the normalization of the reduced scheme. -/
theorem pushforward151 (cm : CohenMacaulay (P.normalized e)) :
    let F := (P.reducedPencil e S restriction).fixedRing
    Module.Finite F (P.normalized e) ∧ FullDepth F (P.normalized e) ∧ CohenMacaulay F := by
  letI : FiniteDimensional k L := Module.Finite.of_basis e
  let H := P.reducedPencil e S restriction
  letI := H.finite
  letI := P.finite_normalization e S restriction
  letI : Module.Finite (ReducedCoord e) (P.normalized e) := Module.Finite.trans (P.imageRing e) _
  exact Ginzburg.push_cm H.lifted H.tame cm

end OrbitData
end
end Commuting
