import Commuting.Synthesis
import Commuting.Homology
import Commuting.Slice
import Commuting.Comparison

open CategoryTheory HomologicalComplex
namespace Commuting
noncomputable section
universe u v w
variable {k L ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (B : Type u) [CommRing B] [Algebra (Coord e) B]
    [Algebra (Ambient ι k) B] [IsScalarTower (Ambient ι k) (Coord e) B]
    {C : Type v} [Category.{w} C] (D : Cᵒᵖ ⥤ C)

/-- The derived geometry required before applying the algebraic splitting
argument. The category C models the ambient derived category, H its H⁰
on affine sections. Pairings and comparison maps remain explicit inputs. -/
structure FlagInput where
  H : C ⥤ ModuleCat.{u} (Ambient ι k)
  X : Paired D
  Y : Paired D
  rho : X.obj ⟶ Y.obj
  N : Koszul.Complex (Ambient ι k)
  F : FlagFiltration N
  q : N ⟶ (single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of (Ambient ι k) B)
  [qi : QuasiIso q]
  source : H.obj X.obj ≅ (Exterior.bracketComplex e).homology 0
  target : H.obj Y.obj ≅ (F.J 0).homology 0
  restriction : ∀ z : Coord e,
    ((source ≪≫ Exterior.bracketHZero e).inv ≫ H.map rho ≫
      (target ≪≫ F.lemmaOne q).hom) z = algebraMap (Coord e) B z

namespace FlagInput
variable {e B D} (I : FlagInput e B D)
attribute [local instance] qi

def tau : B →ₗ[Coord e] Coord e :=
  descend (R := Ambient ι k) (show Function.Surjective
    (algebraMap (Ambient ι k) (Coord e)) from Ideal.Quotient.mk_surjective)
    (Paired.tau I.X I.Y I.F I.q I.H (I.source ≪≫ Exterior.bracketHZero e) I.target I.rho)

variable {W : Type*} [Group W] [Fintype W] [DecidableEq W]
    [CharZero k] [IsAlgClosed k]
    (T : kˣ × kˣ →* (B ≃+* B))
    (comm : ∀ u v x, T (u,v) (algebraMap (Coord e) B x) = algebraMap _ _ (dilation e u v x))

include comm in
theorem split (S : Slice e W I.tau) :
    ∃ p : B →ₗ[Coord e] Coord e, Function.LeftInverse p (algebraMap (Coord e) B) :=
  split_by_dilation e T comm I.tau S.sheets.charts

end FlagInput

namespace Paper
variable {G : Type u} (P : OrbitData k L G)
scoped instance ambientAction : Algebra (Ambient ι k) (P.normalized e) :=
  ((P.pullback e).comp (algebraMap (Ambient ι k) (Coord e))).toAlgebra

scoped instance tower : IsScalarTower (Ambient ι k) (Coord e) (P.normalized e) :=
  IsScalarTower.of_algebraMap_eq (R := Ambient ι k) (S := Coord e) (A := P.normalized e) (fun _ => rfl)

variable [IsDomain (P.imageRing e)] {W : Type*} [Group W] [Fintype W] [DecidableEq W]
    (S : OrbitData.Reparam P W) [CharZero k] [IsAlgClosed k]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Main dependency theorem. The affine Koszul homology, filtration
argument, dual transpose, sheet trace, splitting, generic invariants and
CM descent are composed here. See README for the geometric hypotheses. -/
theorem from_flags (I : FlagInput e (P.normalized e) D)
    (slice : Slice e W I.tau)
    (cover : IsDomain (Coord e) → Nonempty (GenericCover (weyl e P S)))
    (cmX : CohenMacaulay (P.normalized e)) :
    (∃ f : Coord e ≃ₐ[Coord e] invariants (weyl e P S),
      (∀ x, (f x : P.normalized e) = P.pullback e x) ∧
      ∀ i x, hasWeight e (P.normalizedScale e) i (f x) ↔ x ∈ biPiece e i) ∧
    IsDomain (Coord e) ∧ IsIntegrallyClosed (Coord e) ∧ CohenMacaulay (Coord e) :=
  normality e P S I.tau slice.sheets.charts cover cmX

end Paper
end
end Commuting
