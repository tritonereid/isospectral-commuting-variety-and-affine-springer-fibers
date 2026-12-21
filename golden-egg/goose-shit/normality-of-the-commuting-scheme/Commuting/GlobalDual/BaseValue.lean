import Commuting.GlobalDual.Base

/-! The action of marked coordinates on nilradical cohomology agrees
with multiplication in the descended algebra. In particular, the two
H⁰ multiplication identities in MarkedFlag are consequences. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module FibreModel
noncomputable section
universe u
variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    (θ : A →+* R) {φ : R →+* S} (N : Koszul.Complex R)

theorem scalar_cohomology (a : R) (x : N.homology 0) :
    homologyMap (a • 𝟙 N) 0 x = a • x := by
  obtain ⟨z,rfl⟩ := classMap_surj _ x
  rw [← class_act,← map_smul]
  exact congrArg (classMap _) (Subtype.ext rfl)

theorem weight_value (a : R) (x : (via θ N).homology 0) :
    (viaHomology θ N 0).hom (homologyMap (weight θ N a) 0 x) =
      (show N.homology 0 from a • (show N.homology 0 from (viaHomology θ N 0).hom x)) := by
  let F := shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0
  have hh := ShortComplex.mapHomologyIso_hom_naturality (F.map (a • 𝟙 N))
    (ModuleCat.restrictScalars θ)
  exact (ConcreteCategory.congr_hom hh x).trans (scalar_cohomology N a _)

variable {N} {d : A} (D : DescentData φ (N.homology 0) (θ d))
    (p : Product R (N.homology 0))

theorem weight_multiplies (a : R) :
    letI := D.ring p
    letI := D.algebra p
    letI := D.ambient p θ
    Multiplies (D.identification θ p).toLinearEquiv (weight θ N a)
      (algebraMap S (N.homology 0) (φ a)) := by
  letI := D.ring p
  letI := D.algebra p
  letI := D.ambient p θ
  rw [multiplies_iff]
  intro x
  rw [← Algebra.smul_def,D.compatible p]
  exact weight_value θ N a x

end
end Commuting.GlobalDual
