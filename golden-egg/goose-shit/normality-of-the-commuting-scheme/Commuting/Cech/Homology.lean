import Commuting.Cech.Basic

namespace Commuting.Cech.Cover
open CategoryTheory
noncomputable section
universe u
variable {k A T : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T] (P : Cover k A T)

def forget : LinearMap.ker P.last →ₗ[k] P.cycles where
  toFun z := ⟨z.val.1,z.val.2,sub_eq_zero.mp z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forget_surjective : Function.Surjective P.forget := by
  rintro ⟨p,t,h⟩
  exact ⟨⟨(p,t),sub_eq_zero.mpr h⟩,rfl⟩

variable [IsDomain T]
theorem forget_injective : Function.Injective P.forget := by
  intro x y h
  have e : x.val.1 = y.val.1 := congrArg Subtype.val h
  have he (z : LinearMap.ker P.last) : P.u z.val.1.1 - P.v z.val.1.2 = P.u P.d * z.val.2 :=
    sub_eq_zero.mp z.property
  apply Subtype.ext
  refine Prod.ext e (mul_left_cancel₀ P.neq' ?_)
  rw [← he,← he,e]

def toCycles : A × A →ₗ[k] LinearMap.ker P.last := P.total.moduleCatToCycles

def cohomologyMap : LinearMap.ker P.last →ₗ[k] P.HZero :=
  (Ideal.Quotient.mkₐ k _).toLinearMap.comp P.forget

theorem maps_boundaries : LinearMap.range P.toCycles = LinearMap.ker P.cohomologyMap := by
  ext z
  change (∃ p, P.toCycles p = z) ↔ Ideal.Quotient.mk P.boundaries (P.forget z) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨⟨p.1,rfl⟩,⟨p.2,rfl⟩⟩
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    exact ⟨(p,q),P.forget_injective (Subtype.ext (Prod.ext hp.symm hq.symm))⟩

def middleEquiv :
    (LinearMap.ker P.last ⧸ LinearMap.range P.toCycles) ≃ₗ[k] P.HZero :=
  (Submodule.quotEquivOfEq _ _ P.maps_boundaries).trans
    (P.cohomologyMap.quotKerEquivOfSurjective
      ((Ideal.Quotient.mkₐ_surjective k P.boundaries).comp P.forget_surjective))

/-- H⁰ of the total complex really is the specified quotient algebra
as a module. The comparison sends a zero-cycle to the two frame
sections modulo the local equations. -/
def middle : P.complex.homology 0 ≅ ModuleCat.of k P.HZero :=
  Three.middle P.total ≪≫ P.total.moduleCatHomologyIso ≪≫ P.middleEquiv.toModuleIso

end
end Commuting.Cech.Cover
