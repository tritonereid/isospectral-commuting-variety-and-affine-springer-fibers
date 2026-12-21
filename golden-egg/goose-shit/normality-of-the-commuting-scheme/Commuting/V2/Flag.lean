import Commuting.V2.Triangular
import Commuting.LayerV2.Actual

/-! The Cartan filtration on the actual Čech complexes. -/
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

def flagCompatibility : (borel e C t).Compatible (nil e C t) (dualSplit C) where
  cycles := borel_c e C t
  fix := borel_fix e C t
  project := borel_project e C t

def flagSplit : Triangular (nil e C t).total (borel e C t).total (finrank k H) :=
  Bundle.triangular (finBasis k H).dualBasis (flagCompatibility e C t)

end
end Commuting.V2
