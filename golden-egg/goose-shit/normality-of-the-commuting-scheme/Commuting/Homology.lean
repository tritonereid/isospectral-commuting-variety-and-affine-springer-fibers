import Commuting.Exterior
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace Commuting.Exterior
open CategoryTheory ExteriorAlgebra
noncomputable section
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (d : Module.Dual R M)

def augmentation : (⋀[R]^0 M) →ₗ[R] (R ⧸ LinearMap.range d) :=
  (LinearMap.range d).mkQ.comp
    (algebraMapInv.toLinearMap.comp (⋀[R]^0 M).subtype)

theorem aug_surj : Function.Surjective (augmentation d) := by
  intro z
  obtain ⟨r,rfl⟩ := Submodule.mkQ_surjective _ z
  refine ⟨⟨algebraMap R _ r, ?_⟩, congrArg (LinearMap.range d).mkQ
    (algebraMap_leftInverse M r)⟩
  rw [exteriorPower,pow_zero]
  exact Submodule.mem_one.mpr ⟨_,rfl⟩

theorem range_delta : LinearMap.range (differential d 0) = LinearMap.ker (augmentation d) := by
  ext x
  obtain ⟨x,hx⟩ := x
  rw [exteriorPower,pow_zero,Submodule.mem_one] at hx
  obtain ⟨r,rfl⟩ := hx
  rw [LinearMap.mem_ker]
  change _ ↔ (LinearMap.range d).mkQ (algebraMapInv (algebraMap R (ExteriorAlgebra R M) r)) = 0
  rw [algebraMap_leftInverse M r,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨y,hy⟩,he⟩
    rw [exteriorPower,zero_add,pow_one] at hy
    obtain ⟨m,rfl⟩ := hy
    refine ⟨m,(algebraMap_leftInverse M).injective ?_⟩
    exact (CliffordAlgebra.contractLeft_ι _ d m).symm.trans (congrArg Subtype.val he)
  · rintro ⟨m,hm⟩
    refine ⟨⟨ι R m, ?_⟩,Subtype.ext ?_⟩
    · rw [exteriorPower,zero_add,pow_one]
      exact LinearMap.mem_range_self _ _
    · exact (CliffordAlgebra.contractLeft_ι _ d m).trans (congrArg _ hm)

def hZero : (complex d).homology 0 ≅ ModuleCat.of R (R ⧸ LinearMap.range d) := by
  have e : (complex d).d 1 0 = delta d 0 := ChainComplex.of_d _ _ _ 0
  refine (complex d).isoHomologyι₀ ≪≫
    ((complex d).opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso
      (Limits.cokernelIsCokernel ((complex d).d 1 0)) ≪≫ ?_
  rw [e]
  refine ModuleCat.cokernelIsoRangeQuotient _ ≪≫ ?_
  exact ((Submodule.quotEquivOfEq _ _ (range_delta d)).trans
    (LinearMap.quotKerEquivOfSurjective _ (aug_surj d))).toModuleIso

variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι₀]
    (e : Module.Basis ι₀ k L)

/-- H⁰(Kg), with the scheme-theoretic, unradicalized ideal. -/
def bracketHZero : (bracketComplex e).homology 0 ≅ ModuleCat.of (Ambient ι₀ k) (Coord e) :=
  hZero (dMinusOne e) ≪≫ (Submodule.quotEquivOfEq _ _ (boundaries e)).toModuleIso

end
end Commuting.Exterior
