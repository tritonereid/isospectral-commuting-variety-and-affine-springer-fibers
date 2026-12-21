import Commuting.V2.Model

/-! The zeroth filtered term consists of all sections. -/
namespace Commuting.V2
open CategoryTheory HomologicalComplex Module LieAlgebra Flag GlobalDual FibreModel Inner
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] [Fintype κ] {e : Basis ι k L} {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Chamber H} {t : Basis κ k H}
attribute [local instance] Paper.ambientImage Paper.viaPullback Inner.domain
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 2700000

def ofForms {N B : Koszul.Complex (FourCoordinates ι κ k)}
    (T : Triangular N B (finrank k H))
    (F : MarkedSections e C (ambient ι κ k) (mark e t) B) : SectionModel e C t where
  nil := N
  borel := B
  split := T
  forms := {
    rho := F.rho ≫ (changeBase (ambient ι κ k)).map T.whole.hom
    evaluate g x y h := by
      obtain ⟨q⟩ := F.evaluate g x y h
      exact ⟨{
        out := {
          toFun z := q.out z.val
          map_add' x y := map_add q.out x.val y.val
          map_smul' a x := q.out.map_smulₛₗ a x.val }
        kills := fun w => q.kills w.val
        natural := q.natural }⟩ }

end
end Commuting.V2
