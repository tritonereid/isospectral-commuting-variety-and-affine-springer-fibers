import Commuting.V2.Model
import Commuting.V2.Stacks

/-! From proper duality and (1) to a transpose detected by ordinary
restriction to Cartan planes. No comparison of the trace under an
étale base change is assumed. -/
namespace Commuting.V2
open CategoryTheory HomologicalComplex Module LieAlgebra Flag GlobalDual FibreModel Inner
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] {e : Basis ι k L} {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Chamber H} {t : Basis κ k H}
attribute [local instance] Paper.ambientImage Paper.viaPullback Inner.domain
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 2700000

namespace SectionModel.Gi453
variable {M : SectionModel e C t} (g : M.Gi453)

abbrev Y := g.coherentB.model
abbrev y : g.Y ⟶ M.B := g.coherentB.toComplex
abbrev Stacks := ProperDuality (ambient ι κ k) (M.split.J 0) g.y (Fintype.card ι)

def J : g.Y.homology 0 ≃ₗ[Ambient ι k] Xnorm e H :=
  (isoOfQuasiIsoAt g.y 0 ≪≫ g.equationTwo).toLinearEquiv

theorem equationTwo_multiplies (z : FourCoordinates ι κ k) :
    Multiplies g.equationTwo.toLinearEquiv (weight (ambient ι κ k) (M.split.J 0) z)
      (algebraMap _ (Xnorm e H) (mark e t z)) := by
  have h := weight_natural (ambient ι κ k) z
    (M.split.tower.proj 0 ≫ M.split.tower.bottom.hom)
  rw [Functor.map_comp] at h
  apply (g.multiplies z).replace _ (Homotopy.ofEq h)
  intro x
  rw [homologyMap_comp]
  rfl

end SectionModel.Gi453
end
end Commuting.V2
