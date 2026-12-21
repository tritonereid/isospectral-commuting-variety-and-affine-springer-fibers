import Commuting.GlobalDual.Sections
import Commuting.GlobalDual.Triangular
import Commuting.Syzygy.Filtration
import Commuting.FourCoordinates

/-! A chain presentation of the two complexes of flag sections on
pages 1–2. The coordinate maps on the ambient and marked polynomial
algebras are fixed. The model contains no vanishing, comparison with
the normalization, duality, trace, or splitting assumption. -/
namespace Commuting.V2
open CategoryTheory HomologicalComplex Module LieAlgebra Flag GlobalDual FibreModel Inner
noncomputable section
universe u
variable {k L ι κ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [HasCentralRadical k L]
    [Fintype ι] [Fintype κ] {e : Basis ι k L} {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    {C : Chamber H} {t : Basis κ k H}
attribute [local instance] Paper.ambientImage Paper.viaPullback Inner.domain
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 2700000

abbrev ambient (ι κ k : Type u) [Field k] : Ambient ι k →+* FourCoordinates ι κ k :=
  (MvPolynomial.rename Sum.inl).toRingHom

abbrev mark (e : Basis ι k L) (t : Basis κ k H) : FourCoordinates ι κ k →+* (data H).imageRing e :=
  ((data H).fourMap e t.coord).toRingHom

/-- The upper triangular change of coordinates is the only information
about the exterior filtration required here. The evaluations are on
forms before applying a duality functor. -/
structure SectionModel (e : Basis ι k L) (C : Chamber H) (t : Basis κ k H) where
  nil : Koszul.Complex (FourCoordinates ι κ k)
  borel : Koszul.Complex (FourCoordinates ι κ k)
  split : Triangular nil borel (finrank k H)
  forms : MarkedSections e C (ambient ι κ k) (mark e t) (split.J 0)

section
variable {A R S T : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T]
    (θ : A →+* R) (π : R →+* S) (hπ : ∀ a, algebraMap A S a = π (θ a))

def forgetMarked (hπ : ∀ a, algebraMap A S a = π (θ a)) :
    (ModuleCat.restrictScalars θ).obj (chartModule π T) ≅ ModuleCat.of A T :=
  LinearEquiv.toModuleIso (X₁ := ((ModuleCat.restrictScalars θ).obj (chartModule π T))) (X₂ := T) {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro a x
      change algebraMap S T (π (θ a)) * (show T from x) = a • (show T from x)
      rw [← hπ,← IsScalarTower.algebraMap_apply A S T,Algebra.smul_def] }
end

namespace SectionModel
variable (M : SectionModel e C t)
abbrev N := via (ambient ι κ k) M.nil
abbrev F := (M.split.tower.via (ambient ι κ k)).filtration
abbrev B := M.F.J 0

/-- The two assertions of (1), using the module structure from the
map to the marked affine space. -/
structure Gi453 where
  van : ∀ i : ℤ, i ≠ 0 → Limits.IsZero (M.nil.homology i)
  zero : M.nil.homology 0 ≅ chartModule (mark e t) (Xnorm e H)

namespace Gi453
variable {M} (g : M.Gi453)
include g

omit [Fintype κ] in
theorem vanish (i : ℤ) (hi : i ≠ 0) : Limits.IsZero (M.N.homology i) :=
  (((ModuleCat.restrictScalars (ambient ι κ k)).map_isZero (g.van i hi))).of_iso
    (viaHomology _ _ i)

omit [Fintype κ] in
theorem positive (i : ℤ) (hi : 0 < i) : Limits.IsZero (M.N.homology i) :=
  g.vanish i hi.ne'

def identify : M.N.homology 0 ≅ ModuleCat.of (Ambient ι k) (Xnorm e H) :=
  viaHomology (ambient ι κ k) M.nil 0 ≪≫
    (ModuleCat.restrictScalars _).mapIso g.zero ≪≫
    forgetMarked (ambient ι κ k) (mark e t) (fun a => ((data H).four_first e t.coord a).symm)

omit [Fintype κ] in
theorem multiplies (z : FourCoordinates ι κ k) :
    Multiplies g.identify.toLinearEquiv (weight (ambient ι κ k) M.nil z)
      (algebraMap _ (Xnorm e H) (mark e t z)) := by
  rw [multiplies_iff]
  intro x
  let f := viaHomology (ambient ι κ k) M.nil 0
  change g.zero.hom (f.hom (homologyMap (weight (ambient ι κ k) M.nil z) 0 x)) =
    algebraMap _ (Xnorm e H) (mark e t z) * (show Xnorm e H from g.zero.hom (f.hom x))
  dsimp only [f]
  rw [weight_value]
  exact g.zero.hom.hom.map_smul z _

def coherent : Syzygy.Coherent M.N where
  a := -1
  b := 1
  below i hi := g.vanish i (by omega)
  above i hi := g.vanish i (by omega)
  finite i := by
    by_cases h : i = 0
    · subst i
      letI := weyl_finite H
      letI := Fintype.ofFinite (W H)
      letI : Module.Finite (Ambient ι k) ((data H).imageRing e) :=
        ((data H).finite_projection e (V H)
          (Paper.restriction e (affine k L) (integrates k L) (fixesCenter k L))).comp
          (RingHom.Finite.of_surjective (Ideal.Quotient.mk (bracketIdeal e)) Ideal.Quotient.mk_surjective)
      letI := (data H).finite_normalization e (V H)
        (Paper.restriction e (affine k L) (integrates k L) (fixesCenter k L))
      letI : Module.Finite (Ambient ι k) (Xnorm e H) := Module.Finite.trans ((data H).imageRing e) _
      exact Module.Finite.of_surjective g.identify.inv.hom g.identify.toLinearEquiv.symm.surjective
    haveI := ModuleCat.subsingleton_of_isZero (g.vanish i h)
    infer_instance

def coherentB : Syzygy.Coherent M.B := g.coherent.borel M.F

omit [Fintype κ] in
theorem ideal_vanish (i : ℤ) (hi : 0 ≤ i) : Limits.IsZero ((M.F.J 1).homology i) :=
  M.F.vanish g.vanish i hi

/-- The canonical map in (2), not an arbitrary comparison of dimensions. -/
def equationTwo : M.B.homology 0 ≅ ModuleCat.of (Ambient ι k) (Xnorm e H) := by
  letI := M.F.iso_proj g.vanish
  exact asIso (homologyMap (M.F.proj 0) 0) ≪≫
    (homologyFunctor _ _ 0).mapIso M.F.bottom ≪≫ g.identify

end Gi453
end SectionModel
end
end Commuting.V2
