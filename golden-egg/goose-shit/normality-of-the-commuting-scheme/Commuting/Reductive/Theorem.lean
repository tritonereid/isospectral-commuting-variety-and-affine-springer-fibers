import Commuting.Chevalley.Theorem
import Commuting.Reductive.Volume
import Mathlib.Algebra.Lie.CartanExists

/-! The conditional main result for a reductive Lie algebra, with the ordinary
restriction theorem, the finite Weyl group and the invariant form supplied. -/
namespace Commuting.Paper
open CategoryTheory LieAlgebra LieModule Flag Reductive
noncomputable section
universe u v w v' w'
variable {k L ι G : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [Fintype ι] (e : Module.Basis ι k L)
    [Group G] [FiniteDimensional k L] [HasCentralRadical k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates) (c : A.FixesCenter)
    (C : Chamber H)

attribute [local instance] imageTower
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2400000

include U E c in
theorem restriction :
    (A.orbit (Reductive.diagonal H)).Chevalley e (A.representatives H (Reductive.diagonal H)).reparam :=
  U.reductive e _ (Adjoint.separates c) E

def gi151_image :
    let D := Reductive.diagonal H
    let P := A.orbit D
    let S := (A.representatives H D).reparam
    letI := Adjoint.finite_center H D (Adjoint.separates c)
    letI := Fintype.ofFinite (A.W H)
    letI := P.image_domain e (U.action D)
    P.projectedNorm e ≃ₐ[P.projected e] (P.restrictedPencil e S
      (restriction e U E c)).fixedRing :=
  projected151 e U E _ (Adjoint.separates c)

variable {Cat : Type v} [Category.{w} Cat] (𝔻 : Catᵒᵖ ⥤ Cat)
    (T : Type u) [CommRing T] [Nontrivial T]
    [Algebra ((A.orbit (Reductive.diagonal H)).imageRing e) T]
    [Module.Finite ((A.orbit (Reductive.diagonal H)).imageRing e) T]
    [Algebra (Ambient ι k) T]
    [IsScalarTower (Ambient ι k) ((A.orbit (Reductive.diagonal H)).imageRing e) T]

theorem geometry_of_reductive :
    FlagConclusion.{u,v,w,v',w'} e U E C (Reductive.diagonal H) (Adjoint.separates c) 𝔻 T :=
  reductiveGeometry e U E C _ _ 𝔻 T (Reductive.invariant k L)

end
end Commuting.Paper
