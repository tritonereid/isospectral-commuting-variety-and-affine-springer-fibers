import Commuting.V2.Duality
import Commuting.ShortV2.Main

/-! Normality of the commuting scheme, second manuscript.
The input from Gi 4.5.3 is restricted to cohomological concentration
and the marked module identification. Proper duality is comparison
with a determinant-valued internal Hom on the explicit frame nerve. -/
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

/-- Gi 4.5.3 in the frame Čech model. -/
abbrev Ginzburg (e : Basis ι k L) (C : Chamber H) (t : Basis κ k H) :=
  (sections e C t).Gi453

/-- Gi 1.3.5 concerns the normalization of the reduced scheme. -/
abbrev Gi135 (e : Basis ι k L) :=
  CohenMacaulay (ShortV2.reducedNormalization (Coord e))

variable (gi : Ginzburg e C t) (st : Stacks e C t)
include gi st

/-- The proposition. -/
theorem proposition :
    ∃ p : Xnorm e H →ₗ[Ambient ι k] Coord e, Function.LeftInverse p ((data H).pullback e) ∧
      ∀ i x, hasWeight e ((data H).normalizedScale e) i x → p x ∈ biPiece e i := by
  obtain ⟨D⟩ := duality gi st
  exact gi.shortProposition D

/-- The fixed-ring isomorphism and normality are independent of Gi 1.3.5. -/
theorem normality :
    Nonempty (GradedFixedIso (biPiece e) (pieces e (data H)) (Inner.weyl e H)) ∧
    IsDomain (Coord e) ∧ IsIntegrallyClosed (Coord e) := by
  obtain ⟨D⟩ := duality gi st
  exact gi.shortFixedRing D

/-- The theorem, with the specified pullback and both weights. -/
theorem main (cm : Gi135 e) : Paper.Conclusion e (data H) (V H) := by
  obtain ⟨D⟩ := duality gi st
  exact gi.shortMain D cm

end
end Commuting.V2
