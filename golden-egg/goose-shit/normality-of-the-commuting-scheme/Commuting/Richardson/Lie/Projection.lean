import Commuting.Richardson.Lie.Syzygy
import Commuting.Richardson.Dominance

/-! At the generic point of each component of the commuting scheme,
the first coordinate is generic in the whole Lie algebra. -/
namespace Commuting.Richardson
open Module MvPolynomial LieAlgebra Reductive
noncomputable section
universe u
variable {k L ι K : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) [Field K] [Algebra k K] [CharZero K] [IsAlgClosed K]
    (x y : ι → K) (h : Generic (Sum.elim x y) (equation e))
    (hr : Realizes (Sum.elim x y) k)

include h hr in
theorem first_dominant : Function.Surjective (values x k) := by
  classical
  refine dominance x y (centralizer e (x := x)) (allRel e x y)
    (gramEquiv e (form k L) (form_nondegenerate k L) K) ?_
    (fun d => vertical e d h) (full e h hr) (d_dualVec e y (form k L))
    (extra e x y) (trace_orthogonal e x y)
  have ht := tangent_bound _ h hr
  rw [Fintype.card_sum,add_assoc] at ht
  exact Nat.le_of_add_le_add_left ht

include h hr in
theorem first_generic : Function.Injective (aeval x : MvPolynomial ι k →ₐ[k] K) := by
  intro p q he
  apply sub_eq_zero.mp
  apply generic_coordinates x _ (first_dominant e x y h hr)
  rw [map_sub,he,sub_self]
end
end Commuting.Richardson
