import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.NoZeroSMulDivisors.Prod
import Commuting.V2.Projection
import Commuting.Dilations

/-! The (0,0) projection evaluates at the origin on the scheme-theoretic quotient. -/
namespace Commuting.V2
open DirectSum MvPolynomial
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L)

theorem proj_origin (a : Coord e) :
    proj (biPiece e) 0 a = algebraMap k (Coord e) (point e 0 0 (lie_zero _) a) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [point_mk,origin_eval]
  change Ideal.Quotient.mk (bracketIdeal e)
    ((weightedDecomposition k biweight).decompose' p 0 : Ambient ι k) = _
  rw [weightedDecomposition.decompose'_apply,weightedHomogeneousComponent_zero p
    (show ∀ i : ι ⊕ ι, biweight i ≠ 0 by rintro (i|i) <;> simp [biweight])]
  rfl

end
end Commuting.V2
