import Commuting.Flags.Trace
import Commuting.Parameter.Theorem

/-! Conditional entrance using actual flags and functionals on
their fibres over every point of the open union. -/
namespace Commuting.Paper
open CategoryTheory LieAlgebra LieModule Flag Flag.Chamber
noncomputable section
universe u v w v' w'
variable {k L ι G : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [Fintype ι] (e : Module.Basis ι k L)
    [Group G] [FiniteDimensional k L]
    {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (A : Adjoint k L G) (C : Chamber H) (D : Diagonal H)
    {F : L ≃ₗ[k] Module.Dual k L} (inv : Invariant F) (E : C.Exponentials A)
    [Fintype (A.W H)]
    {Cat : Type v} [Category.{w} Cat] (𝔻 : Catᵒᵖ ⥤ Cat)
    (T : Type u) [CommRing T] [Nontrivial T]
    [Algebra ((A.orbit D).imageRing e) T] [Module.Finite ((A.orbit D).imageRing e) T]
    [Algebra (Ambient ι k) T] [IsScalarTower (Ambient ι k) ((A.orbit D).imageRing e) T]

attribute [local instance] imageTower
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

include inv E in
theorem fibreGeometry (U : (A.orbit D).RegularAction)
    (chevalley : (A.orbit D).Chevalley e (A.representatives H D).reparam) :
    let P := A.orbit D
    let S := (A.representatives H D).reparam
    letI := P.image_domain e U
    letI := P.noetherian e S chevalley
    let q := P.parameters e S chevalley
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
      Conclusion e P S := by
  let P := A.orbit D
  let S := (A.representatives H D).reparam
  letI := P.image_domain e U
  letI := P.noetherian e S chevalley
  let q := P.parameters e S chevalley
  letI := q.ambient
  intro _ _ _ I J s ht
  obtain ⟨p,hp⟩ := s.split D inv E e J.tau ht (P.normalizedScale e) (P.pullback_dilation e)
  have hm := J.rankOne.cm
  have hg := from_retraction e P S chevalley p hp hm
  exact ⟨J.Z.vanish,⟨J.rankOne.compare⟩,J.restriction_eq,s.lemmaThree D inv E,⟨p,hp⟩,
    P.dense_of_injective e hp.injective,hm.to_local,hg.2.2.2.to_local,hg⟩

end
end Commuting.Paper
