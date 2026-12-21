import Commuting.Richardson.Lie.Projection
import Commuting.Richardson.Generic
import Commuting.Richardson.Regular
import Commuting.Reductive.Diagonal
import Commuting.Reduced

/-! Richardson density and irreducibility for reductive Lie algebras.
No smoothness or reducedness assertion about the commuting scheme is used. -/
namespace Commuting.Richardson
open Module MvPolynomial LieAlgebra Flag
noncomputable section
universe u
variable {k L ι : Type u} {G : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] (e : Basis ι k L) [Group G]
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
    {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1500000

include U E in
theorem radical (p : Ambient ι k)
    (hp : ∀ (g : G) (a b : H), pairEval e (A.act g a) (A.act g b) p = 0) :
    p ∈ (bracketIdeal e).radical := by
  apply radical_of_generic (equation e) p
  intro K _ _ _ _ a
  let x := fun i => a (Sum.inl i)
  let y := fun i => a (Sum.inr i)
  have ha : a = Sum.elim x y := funext fun i => by cases i <;> rfl
  rw [ha]
  intro h hr
  exact regular_test e (finBasis k H) U E (Reductive.diagonal H) p hp x y
    (first_generic e x y h hr) (zero h)

include U E in
theorem density : (A.orbit (Reductive.diagonal H)).DensePairs e := by
  intro z hz
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n,hn⟩ := radical e H U E p (fun g a b => hz (g,a,b))
  apply (nilpotent_iff_vanish e _).mp
  exact ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

include H U E in
theorem irreducible : IsDomain (ReducedCoord e) := by
  let D := Reductive.diagonal H
  let P := A.orbit D
  letI := P.image_domain e (U.action D)
  exact P.reduced_domain e (density e H U E)

end
end Commuting.Richardson
