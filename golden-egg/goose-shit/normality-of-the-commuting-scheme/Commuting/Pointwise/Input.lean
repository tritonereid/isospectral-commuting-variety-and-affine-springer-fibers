import Commuting.LemmaThree.Theorem

/-! Detection by the fibre of the multiplication pairing, one marked
point at a time. There is no equivariance hypothesis on the functional. -/
namespace Commuting.Inner
open Module LieAlgebra
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
attribute [local instance] Paper.viaPullback domain

def Detected (t : Xnorm e H →ₗ[Coord e] Coord e) : Prop :=
  ∀ (g : adjoint k L) (a b : H), Flag.Regular H a ∨ Flag.Regular H b →
    ∃ z : Xnorm e H, ((data H).projection e (t z)).val (g,a,b) ≠ 0 ∧
      ∀ f : (data H).imageRing e,
        ((data H).projection e (t (algebraMap _ (Xnorm e H) f * z))).val (g,a,b) =
          f.val (g,a,b) * ((data H).projection e (t z)).val (g,a,b)

end
end Commuting.Inner
