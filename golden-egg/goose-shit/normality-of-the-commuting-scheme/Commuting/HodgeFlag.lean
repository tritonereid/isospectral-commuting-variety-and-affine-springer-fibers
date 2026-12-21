import Commuting.Derived
import Commuting.GiComparison

namespace Commuting
open CategoryTheory
noncomputable section
universe u v w
variable {k L ι : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (R T : Type u) [CommRing R] [CommRing T]
    [Algebra (Ambient ι k) R] [Algebra R T] [Algebra (Ambient ι k) T]
    [IsScalarTower (Ambient ι k) R T]
    [IsDomain R] [IsNoetherianRing R] [Module.Finite R T] [Nontrivial T]
    {C : Type v} [Category.{w} C] (D : Cᵒᵖ ⥤ C)

/-- Flag model before the normalization comparison. T models the
associated graded Harish-Chandra object, R the reduced support.
The affine projection has not been assumed to be a monomorphism. -/
structure HodgeFlag where
  H : C ⥤ ModuleCat.{u} (Ambient ι k)
  X : Paired D
  Y : Paired D
  rho : X.obj ⟶ Y.obj
  N : Koszul.Complex (Ambient ι k)
  F : FlagFiltration N
  Z : Ginzburg.Concentrated N T
  rankOne : Ginzburg.RankOne R T
  source : H.obj X.obj ≅ (Exterior.bracketComplex e).homology 0
  target : H.obj Y.obj ≅ (F.J 0).homology 0
  unital : ((source ≪≫ Exterior.bracketHZero e).inv ≫ H.map rho ≫
    (target ≪≫ Ginzburg.borelZero Z rankOne F).hom) (1 : Coord e) =
      (1 : Normalize.Ring R)

namespace HodgeFlag
variable {e R T D} (I : HodgeFlag e R T D)

def sourceIso := I.source ≪≫ Exterior.bracketHZero e
def targetIso := I.target ≪≫ Ginzburg.borelZero I.Z I.rankOne I.F

def restriction : Coord e →ₗ[Ambient ι k] Normalize.Ring R :=
  (I.sourceIso.inv ≫ I.H.map I.rho ≫ I.targetIso.hom).hom

def transpose : Normalize.Ring R →ₗ[Ambient ι k] Coord e :=
  (I.targetIso.inv ≫ I.H.map (I.X.transpose I.Y I.rho) ≫ I.sourceIso.hom).hom

variable [Algebra (Coord e) (Normalize.Ring R)]
    [IsScalarTower (Ambient ι k) (Coord e) (Normalize.Ring R)]

theorem restriction_eq (a : Coord e) :
    I.restriction a = algebraMap (Coord e) (Normalize.Ring R) a := by
  obtain ⟨x,rfl⟩ := (show Function.Surjective (algebraMap (Ambient ι k) (Coord e)) from
    Ideal.Quotient.mk_surjective) a
  have he : I.restriction 1 = 1 := I.unital
  rw [← IsScalarTower.algebraMap_apply (Ambient ι k) (Coord e) (Normalize.Ring R),
    show algebraMap (Ambient ι k) (Coord e) x = x • (1 : Coord e) by simp [Algebra.smul_def],
    map_smul,he,Algebra.smul_def,mul_one]

def tau : Normalize.Ring R →ₗ[Coord e] Coord e :=
  descend (R := Ambient ι k) (show Function.Surjective
    (algebraMap (Ambient ι k) (Coord e)) from Ideal.Quotient.mk_surjective) I.transpose

end HodgeFlag
end
end Commuting
