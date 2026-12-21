import Commuting.V2.Whole
import Commuting.V2.Flag
import Commuting.FormsV2.Global

namespace Commuting.V2
open CategoryTheory Module LieAlgebra Flag GlobalDual Inner
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (C : Chamber H) (t : Basis κ k H)
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1800000

/-- The sections, filtration, restriction, and evaluations, constructed
from a choice of Cartan, positive system, and coordinates. -/
def sections : SectionModel e C t := ofForms (flagSplit e C t) (marked e C t)

end
end Commuting.V2
