import Commuting.Chevalley
import Commuting.OrbitInvariants

namespace Commuting.Pencil
abbrev fixedRing {k V A R W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [CommRing A] [CommRing R] [Algebra k R] [Group W] [Fintype W]
    [IsDomain R] [Algebra A R] {σ : W →* (R ≃+* R)}
    (H : Pencil (algebraMap A R) σ k V) := invariants H.lifted
end Commuting.Pencil

namespace Commuting.OrbitData
noncomputable section
variable {k L ι G : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G)
    {W : Type*} [Group W] (S : Reparam P W)
    [Fintype W] (restriction : P.Chevalley e S)

/-- The reduced closure of the projected simultaneous Cartan pairs.
Identifying this ring with the *entire* reduced commuting variety before
the splitting argument would require the density theorem. -/
abbrev projected := (P.projection e).range

def restrictedPencil :
    Pencil (algebraMap (P.projected e) (P.imageRing e)) (S.action e) k (P.t →ₗ[k] k) :=
  (P.pencil e S restriction).toRange

variable [IsDomain (P.imageRing e)]

abbrev projectedNorm := integralClosure (P.projected e) (FractionRing (P.projected e))

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- First isomorphism of Gi 1.5.1(i) on the reduced image. -/
def corollary151 :
    P.projectedNorm e ≃ₐ[P.projected e] (P.restrictedPencil e S restriction).fixedRing :=
  (P.restrictedPencil e S restriction).normalizationIso Subtype.val_injective

include restriction in
/-- Gi 1.3.5 on the reduced image, starting from Gi 1.3.4 upstairs. -/
theorem corollary135 (cm : CohenMacaulay (P.normalized e)) :
    CohenMacaulay (P.projectedNorm e) :=
  (P.restrictedPencil e S restriction).normalizationCM Subtype.val_injective cm

omit [CharZero k] [IsDomain (P.imageRing e)] in
theorem image_injective (inj : Function.Injective (P.pullback e)) :
    Function.Injective (P.projection e) :=
  fun _ _ h => inj (congrArg (algebraMap (P.imageRing e) (P.normalized e)) h)

def imageEquiv (inj : Function.Injective (P.pullback e)) :
    Coord e ≃+* P.projected e :=
  RingEquiv.ofBijective (P.projection e).rangeRestrict
    ⟨fun _ _ h => P.image_injective e inj (congrArg Subtype.val h),
      (P.projection e).rangeRestrict_surjective⟩

end
end Commuting.OrbitData
