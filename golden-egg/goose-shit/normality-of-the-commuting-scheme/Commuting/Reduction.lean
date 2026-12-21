import Commuting.HodgeFlag
import Commuting.Theorem
import Commuting.FiniteProjection
import Commuting.Irreducible
import Commuting.Normalizer
import Commuting.SheetLine
import Commuting.Reduced

namespace Commuting.Paper
open CategoryTheory
noncomputable section
universe u v w v' w'
variable {k L ι G : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Module.Basis ι k L) (P : OrbitData k L G)

scoped instance ambientImage : Algebra (Ambient ι k) (P.imageRing e) :=
  ((P.projection e).comp (algebraMap (Ambient ι k) (Coord e))).toAlgebra

variable [IsDomain (P.imageRing e)] [CharZero k]
    {W : Type*} [Group W] [Fintype W] [DecidableEq W]
    (S : OrbitData.Reparam P W) (restriction : P.Chevalley e S)
    {C : Type v} [Category.{w} C] (D : Cᵒᵖ ⥤ C)
    (T : Type u) [CommRing T] [Nontrivial T]
    [Algebra (P.imageRing e) T] [Module.Finite (P.imageRing e) T]
    [Algebra (Ambient ι k) T] [IsScalarTower (Ambient ι k) (P.imageRing e) T]

attribute [-instance] ambientAction tower
local instance imageTower : IsScalarTower (Ambient ι k) (Coord e)
    (Normalize.Ring (P.imageRing e)) :=
  IsScalarTower.of_algebraMap_eq (R := Ambient ι k) (S := Coord e) (A := Normalize.Ring (P.imageRing e)) (fun _ => rfl)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- Simultaneous deduction of the proposition, theorem, and CM upstairs.
The three quoted Ginzburg corollaries are no longer hypotheses. The
geometric and Hodge inputs still required are recorded by HodgeFlag,
Chevalley and Slice. -/
theorem reduction [IsAlgClosed k] :
    letI := P.noetherian e S restriction
    ∀ I : HodgeFlag e (P.imageRing e) T D, Slice e W I.tau →
      (∀ z : Coord e, I.restriction z = P.pullback e z) ∧
      (∃ p : P.normalized e →ₗ[Coord e] Coord e, Function.LeftInverse p (P.pullback e)) ∧
      CohenMacaulay (P.normalized e) ∧ Conclusion e P S := by
  letI := P.noetherian e S restriction
  intro I slice
  obtain ⟨p,hp⟩ := split_by_dilation e (P.normalizedScale e) (P.pullback_dilation e)
    I.tau slice.sheets.charts
  have cm := I.rankOne.cm
  exact ⟨I.restriction_eq,⟨p,hp⟩,cm,from_retraction e P S restriction p hp cm⟩

omit [IsDomain (P.imageRing e)] in
set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1600000 in
/-- Variant starting with regular matrix coefficients on G and
ordinary representatives of W. Irreducibility of X and the Weyl
action on the normalization are now derived. -/
theorem geometry [IsAlgClosed k] [Group G] (U : P.RegularAction) (V : P.Representatives W)
    (chevalley : P.Chevalley e V.reparam) :
    letI := P.image_domain e U
    letI := P.noetherian e V.reparam chevalley
    ∀ I : HodgeFlag e (P.imageRing e) T D, Slice e W I.tau →
      (∀ z : Coord e, I.restriction z = P.pullback e z) ∧
      (∃ p : P.normalized e →ₗ[Coord e] Coord e, Function.LeftInverse p (P.pullback e)) ∧
      CohenMacaulay (P.normalized e) ∧ Conclusion e P V.reparam := by
  letI := P.image_domain e U
  exact reduction e P V.reparam chevalley D T

omit [IsDomain (P.imageRing e)] in
set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 2000000 in
/-- Version using the split local models of Lemma 2. No separate
nondegeneracy or polynomiality of the fiber functionals is required.
The compatibility of the local models with the global transpose is
still a geometric input, as are duality and the Hodge comparison. -/
theorem localGeometry [Group G] (U : P.RegularAction) (V : P.Representatives W)
    (chevalley : P.Chevalley e V.reparam) :
    letI := P.image_domain e U
    letI := P.noetherian e V.reparam chevalley
    ∀ (I : HodgeFlag e (P.imageRing e) T D) (s : LocalSheets.{u,v',w',_} e W I.tau),
      (∀ z : Coord e, I.restriction z = P.pullback e z) ∧
      (∃ c : kˣ, ∀ a b, s.reg a ∨ s.reg b → ∀ f : W → k,
        s.fiber a b f = (c:k) * Algebra.trace k (W → k) f) ∧
      (∃ p : P.normalized e →ₗ[Coord e] Coord e, Function.LeftInverse p (P.pullback e)) ∧
      P.DensePairs e ∧ CohenMacaulay (P.normalized e) ∧ Conclusion e P V.reparam := by
  letI := P.image_domain e U
  letI := P.noetherian e V.reparam chevalley
  intro I s
  obtain ⟨p,hp⟩ := split_by_dilation e (P.normalizedScale e) (P.pullback_dilation e)
    I.tau s.sheets.charts
  have cm := I.rankOne.cm
  exact ⟨I.restriction_eq,s.lemmaThree,⟨p,hp⟩,P.dense_of_injective e hp.injective,
    cm,from_retraction e P V.reparam chevalley p hp cm⟩

end
end Commuting.Paper
