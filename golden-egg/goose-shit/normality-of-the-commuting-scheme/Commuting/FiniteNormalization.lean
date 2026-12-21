import Commuting.GiOrbit
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace Commuting.Normalize
open scoped nonZeroDivisors
noncomputable section

/-- Finiteness of normalization over a Noether normalizing subalgebra.
The field extension is separable in characteristic zero. -/
theorem finite_over {A R : Type*} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
    [Algebra A R] [Module.Finite A R] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CharZero A] (inj : Function.Injective (algebraMap A R)) :
    Module.Finite R (Ring R) := by
  let K := FractionRing A
  let L := FractionRing R
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  letI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr inj
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A R L]
    exact (IsFractionRing.injective R L).comp inj
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinj
  letI : Algebra K L := FractionRing.liftAlgebra A L
  haveI : FiniteDimensional K L :=
    Module.Finite.of_isLocalizedModule A⁰ (IsScalarTower.toAlgHom A R L).toLinearMap
  haveI : IsIntegralClosure (Ring R) A L := by
    refine ⟨Subtype.val_injective,fun {x} => ?_⟩
    rw [← IsIntegralClosure.isIntegral_iff (R := R)]
    exact ⟨fun h => h.tower_top,fun h => isIntegral_trans _ h⟩
  haveI : IsScalarTower A (Ring R) L := IsScalarTower.of_algebraMap_eq
    (R := A) (S := Ring R) (A := L) (fun _ => rfl)
  letI : Module.Finite A (Ring R) := IsIntegralClosure.finite A K L (Ring R)
  exact Module.Finite.of_restrictScalars_finite A R _

/-- Normalization of an affine domain over a field of characteristic zero
is finite, independently of any Cohen–Macaulay property. -/
theorem finite (k R : Type*) [Field k] [CharZero k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] : Module.Finite R (Ring R) := by
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin s) k
  letI : Algebra A R := g.toRingHom.toAlgebra
  letI : Module.Finite A R := hf
  exact finite_over (A := A) hg
end
end Commuting.Normalize
