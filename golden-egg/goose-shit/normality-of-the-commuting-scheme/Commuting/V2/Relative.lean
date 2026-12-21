import Commuting.V2.Proper
import Commuting.LayerV2.Actual
import Commuting.ShiftV2.Borel
import Commuting.V2.Model

/-! On the double Borel bundle the relative line is det(T).
On an overlap the argument of an internal Hom transforms by the
inverse change of frame, while the output transforms by det(T). -/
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

open ShiftV2 FormsV2
local notation "T" => L ⧸ C.up

def relativeLine : Twist (borel e C t) (detLine k T) where
  back i p := (p.borel 0 (i.succAbove 0)).dualMap
  rev i p := by
    change (p.borel (i.succAbove 0) 0).dualMap.comp (p.borel 0 (i.succAbove 0)).dualMap = _
    rw [LinearMap.dualMap_comp_dualMap,p.borel_comp,p.borel_self]
    rfl
  line i p := Frame.detT p (i.succAbove 0) 0

def determinant : Orientation k (Dual k C.b) (detLine k T) (finrank k C.b) :=
  ⟨(finBasis k C.b).dualBasis,line k C.b T⟩

omit [Fintype ι] in
theorem determinant_compatible : (determinant C).Compatible (borel e C t) (relativeLine e C t) :=
  fun i p => line_natural k C.b T (p.borel (i.succAbove 0) 0) _
    (Frame.det_borel p (i.succAbove 0) 0)

include e in
theorem shift_degree :
    Fintype.card ι - finrank k T = finrank k C.b := by
  have h := (Frame.degrees C).2.1
  rw [finrank_eq_card_basis e] at h
  omega

/-- Stacks Project, Example 48.3.9 applied to μ, Kb, and O[d],
with μ!O[d] written as det(T)[d−n]. -/
def Stacks : Prop :=
  Tag0GEW (borel e C t) (relativeLine e C t) (ambient ι κ k)
    (Fintype.card ι) (Fintype.card ι - finrank k T)

theorem self_duality {Y : Koszul.Complex (Ambient ι k)}
    {P : Koszul.Complex (FourCoordinates ι κ k)}
    (D : Stacks e C t) (a : P ≅ (borel e C t).total)
    (y : Y ⟶ FibreModel.via (ambient ι κ k) P) [QuasiIso y]
    (hp : GlobalDual.Perfect Y) (kp : KProj Y) :
    Nonempty (ProperDuality (ambient ι κ k) P y (Fintype.card ι)) := by
  rw [Stacks,shift_degree e C] at D
  exact D.pairing (determinant C) (determinant_compatible e C t) a y hp kp

end
end Commuting.V2
