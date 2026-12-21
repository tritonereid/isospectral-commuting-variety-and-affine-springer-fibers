import Commuting.Richardson.Density
import Commuting.Reductive.Theorem
import Commuting.GiPush

/-! The fixed-ring identification for the normalization of the entire
reduced commuting scheme. Density, Chevalley restriction and finiteness
of the Weyl group are theorems. The CM results use the CM part of Gi 1.3.4. -/
namespace Commuting.Paper
open LieAlgebra LieModule Flag
noncomputable section
universe u
variable {k L ι G : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [Fintype ι] (e : Module.Basis ι k L)
    [Group G] [FiniteDimensional k L] [HasCentralRadical k L]
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra]
    {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates) (c : A.FixesCenter)

attribute [local instance] OrbitData.reducedAction
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2400000

abbrev Cnorm [IsDomain (ReducedCoord e)] :=
  integralClosure (ReducedCoord e) (FractionRing (ReducedCoord e))

abbrev fixed :
    let P := A.orbit (Reductive.diagonal H)
    letI := P.image_domain e (U.action (Reductive.diagonal H))
    Subalgebra (ReducedCoord e) (P.normalized e) := by
  let D := Reductive.diagonal H
  let P := A.orbit D
  letI := P.image_domain e (U.action D)
  letI := Adjoint.finite_center H D (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  exact (P.reducedPencil e (A.representatives H D).reparam (restriction e U E c)).fixedRing

/-- Gi 1.5.1(i), the first isomorphism, over the reduced commuting scheme. -/
def gi151 :
    letI := Richardson.irreducible e H U E
    Cnorm e ≃ₐ[ReducedCoord e] fixed e H U E c := by
  let D := Reductive.diagonal H
  let P := A.orbit D
  letI := P.image_domain e (U.action D)
  letI := Adjoint.finite_center H D (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  exact P.reduced151 e _ (restriction e U E c) (Richardson.density e H U E)

include c in
theorem gi135 :
    let P := A.orbit (Reductive.diagonal H)
    letI := P.image_domain e (U.action (Reductive.diagonal H))
    letI := Richardson.irreducible e H U E
    CohenMacaulay (P.normalized e) → CohenMacaulay (Cnorm e) := by
  let D := Reductive.diagonal H
  let P := A.orbit D
  letI := P.image_domain e (U.action D)
  letI := Adjoint.finite_center H D (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  exact P.reduced135 e _ (restriction e U E c) (Richardson.density e H U E)

theorem gi151_module :
    let P := A.orbit (Reductive.diagonal H)
    letI := P.image_domain e (U.action (Reductive.diagonal H))
    let F := fixed e H U E c
    CohenMacaulay (P.normalized e) →
      Module.Finite F (P.normalized e) ∧ FullDepth F (P.normalized e) ∧ CohenMacaulay F := by
  let D := Reductive.diagonal H
  let P := A.orbit D
  letI := P.image_domain e (U.action D)
  letI := Adjoint.finite_center H D (Adjoint.separates c)
  letI := Fintype.ofFinite (A.W H)
  exact P.pushforward151 e _ (restriction e U E c)
end
end Commuting.Paper
