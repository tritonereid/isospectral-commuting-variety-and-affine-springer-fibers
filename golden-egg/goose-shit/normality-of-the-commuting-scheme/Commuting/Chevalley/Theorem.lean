import Commuting.Chevalley.Reductive
import Commuting.Flags.Theorem
import Commuting.GiOrbit

/-! Apply the restriction theorem to the projected normalization and
to the conditional geometric theorem. -/
namespace Commuting.Paper
open CategoryTheory LieAlgebra LieModule Flag Flag.Chamber
noncomputable section
universe u v w v' w'
variable {k L ι G : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [Fintype ι] (e : Module.Basis ι k L)
    [Group G] [FiniteDimensional k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {A : Adjoint k L G} (U : A.Affine) (E : A.Integrates)
    (C : Chamber H) (D : Diagonal H) (Z : A.SeparatesCenter)

attribute [local instance] imageTower
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3000000

/-- Gi 1.5.1(i), the first isomorphism, on the reduced projected
closure. The usual one-element restriction and finiteness of W are proved. -/
def projected151 :
    let P := A.orbit D
    let S := (A.representatives H D).reparam
    letI := Adjoint.finite_center H D Z
    letI := Fintype.ofFinite (A.W H)
    letI := P.image_domain e (U.action D)
    P.projectedNorm e ≃ₐ[P.projected e]
      (P.restrictedPencil e S (U.reductive e D Z E)).fixedRing := by
  letI := Adjoint.finite_center H D Z
  letI := Fintype.ofFinite (A.W H)
  letI := (A.orbit D).image_domain e (U.action D)
  exact (A.orbit D).corollary151 e _ (U.reductive e D Z E)

variable {Cat : Type v} [Category.{w} Cat] (𝔻 : Catᵒᵖ ⥤ Cat)
    (T : Type u) [CommRing T] [Nontrivial T]
    [Algebra ((A.orbit D).imageRing e) T] [Module.Finite ((A.orbit D).imageRing e) T]
    [Algebra (Ambient ι k) T] [IsScalarTower (Ambient ι k) ((A.orbit D).imageRing e) T]

/-- Remaining geometric implication after eliminating Chevalley restriction. -/
def FlagConclusion : Prop :=
    let P := A.orbit D
    let S := (A.representatives H D).reparam
    letI := Adjoint.finite_center H D Z
    letI := Fintype.ofFinite (A.W H)
    letI := P.image_domain e (U.action D)
    letI := P.noetherian e S (U.reductive e D Z E)
    let q := P.parameters e S (U.reductive e D Z E)
    letI := q.ambient
    ∀ (I : Ginzburg.Parameter.Flag e q.Ring (P.imageRing e) T 𝔻),
      let J := assemble e P 𝔻 T q I
      ∀ (s : PointTrace.{u,v',w'} C A), s.Compatible e J.tau →
      (∀ i : ℤ, i ≠ 0 → Limits.IsZero (I.N.homology i)) ∧
      Nonempty (T ≃ₐ[P.imageRing e] P.normalized e) ∧
      (∀ z : Coord e, J.restriction z = P.pullback e z) ∧
      (∃ c : kˣ, ∀ x y, OpenPair A H x y → ∀ f : C.Fibre A x y → k,
        s.t x y f = (c:k) * Algebra.trace k (C.Fibre A x y → k) f) ∧
      (∃ p : P.normalized e →ₗ[Coord e] Coord e, Function.LeftInverse p (P.pullback e)) ∧
      P.DensePairs e ∧ LocalCM (P.normalized e) ∧ LocalCM (Coord e) ∧
      Conclusion e P S

theorem reductiveGeometry {F : L ≃ₗ[k] Module.Dual k L} (inv : Invariant F) :
    FlagConclusion.{u,v,w,v',w'} e U E C D Z 𝔻 T := by
  letI := Adjoint.finite_center H D Z
  letI := Fintype.ofFinite (A.W H)
  exact fibreGeometry e A C D inv (E.positive C) 𝔻 T (U.action D) (U.reductive e D Z E)

section
variable [IsKilling k L] [Algebra ((A.orbit (killing_diagonal H)).imageRing e) T]
    [Module.Finite ((A.orbit (killing_diagonal H)).imageRing e) T]
    [IsScalarTower (Ambient ι k) ((A.orbit (killing_diagonal H)).imageRing e) T]

theorem semisimpleGeometry :
    FlagConclusion.{u,v,w,v',w'} e U E C (killing_diagonal H) A.separates_trivial 𝔻 T :=
  reductiveGeometry e U E C _ _ 𝔻 T (killing_invariant k L)
end
end
end Commuting.Paper
