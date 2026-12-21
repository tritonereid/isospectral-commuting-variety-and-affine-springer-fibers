import Commuting.ShortV2.Torsor
import Commuting.Etale.Comparison

/-! On a normal principal open, one nonvanishing trace value suffices
both for the image and for its normalization. -/
namespace Commuting.OrbitData
open Torsor
noncomputable section
universe u
variable {k L ι G W : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [Fintype ι] (e : Module.Basis ι k L)
    (P : OrbitData k L G) [Group W] [Fintype W] (V : P.Reparam W)
    [IsDomain (P.imageRing e)] (d : Coord e)
    [IsDomain (Localization.Away d)] [IsIntegrallyClosed (Localization.Away d)]
attribute [local instance] projectedAlgebra Paper.viaPullback base
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 2100000

theorem chart_of_trace (res : P.Chevalley e V) (free : FreeOver k d (P.weyl e V))
    (hd : P.projection e d ≠ 0) (t : P.normalized e →ₗ[Coord e] Coord e)
    (z : P.normalized e) (hz : P.projection e (t z) ≠ 0) :
    Cover (localized d (P.weyl e V)) ∧ Function.Surjective (overMap d (P.normalize e)) := by
  letI : Module.Finite (Coord e) (P.imageRing e) := P.finite_projection e V res
  letI := P.finiteType_image e V res
  letI := P.finite_pullback e V res
  letI := P.finiteType_normalized e V res
  have ann (x : Coord e) (hx : algebraMap (Coord e) (P.normalized e) x = 0) : x * t z = 0 := by
    rw [← smul_eq_mul,← map_smul,Algebra.smul_def,hx,zero_mul,map_zero]
  have D := cover_of_annihilator k d _ (P.rational e V res) free hd (t z) hz
    (fun x hx => ann x (by
      change algebraMap _ (P.normalized e) (algebraMap (Coord e) (P.imageRing e) x) = 0
      rw [hx,map_zero]))
  have E := cover_of_annihilator k d _ (P.rational_norm e V res) (P.free_norm e V d free)
    ((map_ne_zero_iff _ (P.normalize_injective e)).mpr hd) (t z)
    ((map_ne_zero_iff _ (P.normalize_injective e)).mpr hz) ann
  exact ⟨D,(D.bijective E _ (overMap_action d (P.normalize e) (P.weyl_base e V))).2⟩

end
end Commuting.OrbitData
