import Commuting.Etale.Maps
import Commuting.Etale.Theorem
import Commuting.Torsor.Comparison

/-! The normalization map is an isomorphism on each of the two opens.
The isomorphism is over the unreduced commuting scheme localized there. -/
namespace Commuting
noncomputable section
universe u
open Torsor Module LieAlgebra Flag
attribute [local instance] OrbitData.projectedAlgebra Paper.viaPullback base
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
variable {k L ι G : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L)
namespace OrbitData
variable (P : OrbitData k L G)

def normalize : P.imageRing e →ₐ[Coord e] P.normalized e where
  __ := algebraMap (P.imageRing e) (P.normalized e)
  commutes' _ := rfl

end OrbitData
namespace Regular
variable [CharZero k] [IsAlgClosed k] [FiniteDimensional k L] [HasCentralRadical k L]
    [Group G] {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates)
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra] [DecidableEq ι]
    (c : A.FixesCenter) (b : Bool)

def normalizeMap (A : Adjoint k L G) : image H e b A →ₐ[chart e b] norm H e b A :=
  overMap (atChart e b) ((orbit H A).normalize e)

theorem equivariant (w : A.W H) (z : image H e b A) :
    normAction U H e b w (normalizeMap e H b A z) =
      normalizeMap e H b A (imageAction H e b A w z) := by
  letI := (orbit H A).image_domain e (U.action (Reductive.diagonal H))
  exact overMap_action (atChart e b) ((orbit H A).normalize e)
    (σ := (orbit H A).weyl e (action H A)) (τ := Paper.weyl e _ (action H A))
    ((orbit H A).weyl_base e (action H A)) w z

include U E c in
theorem bijective : Function.Bijective (normalizeMap e H b A) := by
  letI := Adjoint.finite_center H (Reductive.diagonal H) (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  exact (cover U E H e c b).bijective (norm_cover U E H e c b) _
    (equivariant e U H b)

def iso (U : A.Affine) (E : A.Integrates) (c : A.FixesCenter) :
    image H e b A ≃ₐ[chart e b] norm H e b A :=
  AlgEquiv.ofBijective _ (bijective e U E H c b)

theorem iso_apply (z : (orbit H A).imageRing e) :
    iso e H b U E c (algebraMap _ (image H e b A) z) =
      algebraMap _ (norm H e b A) ((orbit H A).normalize e z) :=
  overMap_apply _ ((orbit H A).normalize e) z

end Regular
end
end Commuting
