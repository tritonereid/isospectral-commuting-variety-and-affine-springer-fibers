import Commuting.Etale.Cartan
import Commuting.Richardson.Theorem

/-! Clearing denominators for invariant functions on X and its
normalization. No reducedness hypothesis on the commuting scheme. -/
namespace Commuting.OrbitData
open Module Torsor
noncomputable section
universe u
variable {k L ι G W : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Basis ι k L) (P : OrbitData k L G) [Group W] (V : Reparam P W)

attribute [local instance] Paper.viaPullback
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000

theorem normalize_injective [IsDomain (P.imageRing e)] :
    Function.Injective (algebraMap (P.imageRing e) (P.normalized e)) :=
  fun _ _ h => IsFractionRing.injective _ (FractionRing (P.imageRing e)) (congrArg Subtype.val h)

theorem weyl_base [IsDomain (P.imageRing e)] (w : W) (z : P.imageRing e) :
    Paper.weyl e P V w (algebraMap (P.imageRing e) (P.normalized e) z) =
      algebraMap (P.imageRing e) (P.normalized e) (P.weyl e V w z) :=
  Normalize.action_base (V.action e) w z

variable [CharZero k] [IsDomain (P.imageRing e)] [Fintype W] (res : P.Chevalley e V)

include res in
theorem rational_norm : RationalFixed (Paper.weyl e P V) := by
  intro z hz
  obtain ⟨a,c,ha,he⟩ := (P.restrictedPencil e V res).denominators Subtype.val_injective z hz
  obtain ⟨x,hx⟩ := a.property
  obtain ⟨y,hy⟩ := c.property
  refine ⟨x,y,?_,?_⟩
  · change algebraMap _ (P.normalized e) (P.projection e x) ≠ 0
    rw [hx]
    exact (map_ne_zero_iff _ (P.normalize_injective e)).mpr fun h => ha (Subtype.ext h)
  · change algebraMap _ (P.normalized e) (P.projection e x) * z =
      algebraMap _ (P.normalized e) (P.projection e y)
    rw [hx,hy]
    exact he

include res in
theorem rational : RationalFixed (P.weyl e V) := by
  intro z hz
  let i := algebraMap (P.imageRing e) (P.normalized e)
  have hi : Function.Injective i := P.normalize_injective e
  have hw (w : W) : Paper.weyl e P V w (i z) = i z := by
    unfold i
    rw [weyl_base,hz]
  obtain ⟨a,c,ha,he⟩ := P.rational_norm e V res (i z) hw
  refine ⟨a,c,?_,hi ?_⟩
  · exact (map_ne_zero_iff i hi).mp ha
  · rw [map_mul]
    exact he

include res in
theorem finite_pullback : Module.Finite (Coord e) (P.normalized e) := by
  letI : Module.Finite (Coord e) (P.imageRing e) := P.finite_projection e V res
  letI := P.finite_normalization e V res
  letI : IsScalarTower (Coord e) (P.imageRing e) (P.normalized e) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.trans (P.imageRing e) _

include res in
theorem finiteType_normalized : Algebra.FiniteType k (P.normalized e) := by
  letI := P.finiteType_image e V res
  letI := P.finite_normalization e V res
  exact Algebra.FiniteType.trans (S := P.imageRing e) inferInstance inferInstance

end
end Commuting.OrbitData
