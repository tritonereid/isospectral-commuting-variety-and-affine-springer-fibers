import Commuting.V2.Lift
import Commuting.V2.Relative
import Commuting.V2.Sections

/-! Application of the proper-duality input to the actual resolution.
K-projectivity and finiteness follow from the cohomological calculation. -/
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

variable (g : (sections e C t).Gi453) (st : Stacks e C t)
include st in
theorem duality : Nonempty g.Stacks :=
  self_duality e C t st (flagSplit e C t).whole.symm g.y g.coherentB.perfect
    ⟨g.coherentB.perfect.projective,g.coherentB.b,Syzygy.top_empty g.coherentB Syzygy.polynomial⟩

end
end Commuting.V2
