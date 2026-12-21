import Commuting.Inner.Affine
import Commuting.Richardson.Theorem

/-! An intrinsic Lie-algebra formulation. The only data for the
fixed-ring isomorphism are a finite-dimensional reductive Lie algebra
over an algebraically closed field of characteristic zero, a basis and
a Cartan subalgebra. The acting group and its coordinate algebra are
constructed above. -/
namespace Commuting.Inner
open Module LieAlgebra Flag
noncomputable section
universe u
variable {k L ι : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) (H : LieSubalgebra k L) [H.IsCartanSubalgebra]

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2400000

theorem irreducible : IsDomain (ReducedCoord e) := by
  obtain ⟨x,h⟩ := exists_isCartanSubalgebra_engel k L
  exact Richardson.irreducible e (LieSubalgebra.engel k x) (affine k L) (integrates k L)

theorem prime : (bracketIdeal e).radical.IsPrime := by
  letI := irreducible e
  have h : (nilradical (Coord e)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp (irreducible e)
  have h' := h.comap (Ideal.Quotient.mk (bracketIdeal e))
  rw [nilradical,Ideal.comap_radical] at h'
  change (RingHom.ker (Ideal.Quotient.mk (bracketIdeal e))).radical.IsPrime at h'
  rwa [Ideal.mk_ker] at h'

abbrev data := (Ad k L).orbit (Reductive.diagonal H)
abbrev W := (Ad k L).W H

theorem density : (data H).DensePairs e :=
  Richardson.density e H (affine k L) (integrates k L)

theorem weyl_finite : Finite (W H) :=
  Adjoint.finite_center H (Reductive.diagonal H) (Adjoint.separates (fixesCenter k L))

abbrev Xnorm := (data H).normalized e

attribute [local instance] irreducible OrbitData.reducedAction

abbrev Cnorm := Paper.Cnorm e
abbrev fixed := Paper.fixed e H (affine k L) (integrates k L) (fixesCenter k L)

/-- The isomorphism used from Gi, Corollary 1.5.1(i). -/
def gi151 : Cnorm e ≃ₐ[ReducedCoord e] fixed e H :=
  Paper.gi151 e H (affine k L) (integrates k L) (fixesCenter k L)

/-- Gi, Corollary 1.3.5, from the CM assertion of Theorem 1.3.4. -/
theorem gi135 (cm : CohenMacaulay (Xnorm e H)) : CohenMacaulay (Cnorm e) :=
  Paper.gi135 e H (affine k L) (integrates k L) (fixesCenter k L) cm

/-- The pushforward is a finite maximal CM module if Xnorm is CM. -/
theorem gi151_module (cm : CohenMacaulay (Xnorm e H)) :
    Module.Finite (fixed e H) (Xnorm e H) ∧ FullDepth (fixed e H) (Xnorm e H) ∧
      CohenMacaulay (fixed e H) :=
  Paper.gi151_module e H (affine k L) (integrates k L) (fixesCenter k L) cm

end
end Commuting.Inner
