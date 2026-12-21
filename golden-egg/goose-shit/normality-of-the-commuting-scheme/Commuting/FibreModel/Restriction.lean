import Commuting.Koszul
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Restricting a cochain complex to an affine principal open.
The comparison with the affine model can be given by an isomorphism
in the actual derived category. Flatness implies that homology
of the localized complex is the localization of homology. -/
namespace Commuting.FibreModel
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
universe u
variable {A : Type u} [CommRing A] (d : A) (N K : Koszul.Complex A)

abbrev over := ModuleCat.of A (Localization.Away d)

def localized : Koszul.Complex A :=
  ((tensorLeft (over d)).mapHomologicalComplex (ComplexShape.up ℤ)).obj N

def Restricts : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  Nonempty (DerivedCategory.Q.obj (localized d N) ≅ DerivedCategory.Q.obj K)

theorem of_quasi (f : localized d N ⟶ K) [QuasiIso f] : Restricts d N K := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  exact ⟨asIso (DerivedCategory.Q.map f)⟩

def localized_homology (n : ℤ) :
    (localized d N).homology n ≅ (tensorLeft (over d)).obj (N.homology n) := by
  letI : Module.Flat A (over d) := Localization.flat _
  letI : (tensorLeft (over d)).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ (Module.Flat.lTensor_shortComplex_exact _)
  exact (N.sc n).mapHomologyIso (tensorLeft (over d))

variable {d N K}

theorem Restricts.iso (h : Restricts d N K) (n : ℤ) :
    Nonempty ((tensorLeft (over d)).obj (N.homology n) ≅ K.homology n) := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  obtain ⟨u⟩ := h
  exact ⟨(localized_homology d N n).symm ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).symm.app _ ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).mapIso u ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) n).app _⟩

theorem Restricts.on_homology (h : Restricts d N K) (n : ℤ) :
    ∃ η : N.homology n →ₗ[A] K.homology n, IsLocalizedModule (Submonoid.powers d) η := by
  obtain ⟨u⟩ := h.iso n
  let g := TensorProduct.mk A (Localization.Away d) (N.homology n) 1
  exact ⟨u.toLinearEquiv.toLinearMap.comp g,IsLocalizedModule.of_linearEquiv _ g u.toLinearEquiv⟩

end
end Commuting.FibreModel
