import Commuting.Etale.Rational

/-! Lifting the torsor criterion from the reduced image to its
normalization, over any normal open with free Weyl action. -/
namespace Commuting.OrbitData
open Module Torsor
noncomputable section
universe u
variable {k L ι G W : Type u} [Field k] [IsAlgClosed k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) (P : OrbitData k L G) [Group W] (V : Reparam P W)
    [IsDomain (P.imageRing e)] (d : Coord e) (hf : FreeOver k d (P.weyl e V))

attribute [local instance] Paper.viaPullback base
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000

omit [IsAlgClosed k] in
include hf in
theorem free_norm : FreeOver k d (Paper.weyl e P V) := by
  intro φ hd w hw
  let i := IsScalarTower.toAlgHom k (P.imageRing e) (P.normalized e)
  refine hf (φ.comp i) hd w (fun z => ?_)
  exact (congrArg φ (P.weyl_base e V w z).symm).trans (hw (i z))

variable [CharZero k] [Fintype W] (res : P.Chevalley e V) (density : P.DensePairs e)
    [IsDomain (Localization.Away d)] [IsIntegrallyClosed (Localization.Away d)]

include density in
omit [CharZero k] [IsDomain (P.imageRing e)] in
theorem nil_projection (a : Coord e) (h : algebraMap (Coord e) (P.imageRing e) a = 0) :
    IsNilpotent a := by
  rw [← mem_nilradical,← P.ker_projection e density,RingHom.mem_ker]
  exact h

include res density hf

theorem cover : Cover (localized d (P.weyl e V)) := by
  letI : Module.Finite (Coord e) (P.imageRing e) := P.finite_projection e V res
  letI := P.finiteType_image e V res
  exact of_regular k d _ (P.nil_projection e density) (P.rational e V res) hf

theorem cover_norm : Cover (localized d (Paper.weyl e P V)) := by
  letI := P.finite_pullback e V res
  letI := P.finiteType_normalized e V res
  have hn (a : Coord e) (h : algebraMap (Coord e) (P.normalized e) a = 0) :
      IsNilpotent a :=
    P.nil_projection e density a ((map_eq_zero_iff _ (P.normalize_injective e)).mp h)
  exact of_regular k d _ hn (P.rational_norm e V res) (P.free_norm e V d hf)

end
end Commuting.OrbitData
