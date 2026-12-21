import Commuting.Normalization
import Commuting.OrbitField

namespace Commuting.Ginzburg
noncomputable section
variable {A R : Type*} [CommRing A] [CommRing R] [IsDomain A] [IsDomain R]
    [Algebra A R]

/-- Clearing denominators constructs the embedding of the intermediate
ring in Frac A. No choice of a common denominator is required. -/
theorem embedding_of_birational (inj : Function.Injective (algebraMap A R))
    (bir : Birational (algebraMap A R)) :
    ∃ j : R →ₐ[A] FractionRing A, Function.Injective j := by
  let L := FractionRing R
  let i := IsScalarTower.toAlgHom A R L
  have hi : Function.Injective i := IsFractionRing.injective R L
  have hf : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A R L]
    exact hi.comp inj
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hf
  letI : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  let l := IsScalarTower.toAlgHom A (FractionRing A) L
  have mem (z : R) : i z ∈ l.range := by
    obtain ⟨a,c,ha,he⟩ := bir z
    refine ⟨algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) a,?_⟩
    change l (_ / _) = i z
    rw [map_div₀,l.commutes,l.commutes,div_eq_iff ((map_ne_zero_iff _ hf).mpr ha)]
    rw [← i.commutes,← i.commutes,mul_comm,← map_mul,he]
  let q := i.codRestrict l.range mem
  refine ⟨(AlgEquiv.ofInjective l l.injective).symm.toAlgHom.comp q,?_⟩
  intro x y h
  have h' : q x = q y := (AlgEquiv.ofInjective l l.injective).symm.injective h
  exact hi (congrArg Subtype.val h')

/-- A birational, integral, normal extension is the normalization. -/
def normalized_of_birational [IsIntegrallyClosed R] [Algebra.IsIntegral A R]
    (inj : Function.Injective (algebraMap A R)) (bir : Birational (algebraMap A R)) :
    integralClosure A (FractionRing A) ≃ₐ[A] R :=
  intermediate (embedding_of_birational inj bir).choose (embedding_of_birational inj bir).choose_spec

end
end Commuting.Ginzburg
