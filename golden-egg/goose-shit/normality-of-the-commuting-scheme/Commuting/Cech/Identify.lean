import Commuting.Cech.Zero

namespace Commuting.Cech
open CategoryTheory ExteriorAlgebra
noncomputable section
universe u
variable {k A T : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing T] [Algebra k T]

namespace Cover
variable (P : Cover k A T) (b : T) [IsDomain T]

theorem class_surj : Function.Surjective (P.borelClass b) :=
  (Ideal.Quotient.mkₐ_surjective k (P.borelBoundaries b)).comp P.sections_surjective

theorem class_kernel (x : (P.trunc b).X 0) :
    P.borelClass b x = 0 ↔ ∃ z : (P.trunc b).X 1, (P.trunc b).d 1 0 z = x := by
  have e : (P.trunc b).d 1 0 = P.delta b 0 := ChainComplex.of_d _ _ _ 0
  rw [e]
  exact P.borelClass_zero b x

def identify : (P.trunc b).homology 0 ≃ₗ[k] P.BorelHZero b :=
  Chain.identify (P.trunc b) (P.borelClass b) (P.class_surj b) (P.class_kernel b)

theorem identify_cls (x : (P.trunc b).X 0) :
    P.identify b (Chain.cls (P.trunc b) x) = P.borelClass b x :=
  Chain.identify_cls _ _ _ _ x

end Cover

namespace Ambient
variable {k L I : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype I] (e : Module.Basis I k L)

abbrev bracket := complex k (dMinusOne e)

def toCoord : (bracket e).X 0 →ₗ[k] Coord e :=
  ((Ideal.Quotient.mkₐ k _).toLinearMap.comp
    (algebraMapInv.toLinearMap.restrictScalars k)).comp
      ((⋀[Commuting.Ambient I k]^0 (I → Commuting.Ambient I k)).subtype.restrictScalars k)

theorem toCoord_surj : Function.Surjective (toCoord e) := by
  intro y
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨⟨algebraMap _ _ r,?_⟩,?_⟩
  · rw [exteriorPower,pow_zero]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  · exact congrArg (Ideal.Quotient.mk _) (algebraMap_leftInverse (I → Commuting.Ambient I k) r)

theorem toCoord_kernel (x : (bracket e).X 0) :
    toCoord e x = 0 ↔ ∃ z : (bracket e).X 1, (bracket e).d 1 0 z = x := by
  have h : (bracket e).d 1 0 = delta k (dMinusOne e) 0 := ChainComplex.of_d _ _ _ 0
  rw [h]
  change ↥(⋀[Commuting.Ambient I k]^0 (I → Commuting.Ambient I k)) at x
  change Ideal.Quotient.mk (bracketIdeal e) (algebraMapInv x.val) = 0 ↔
    x ∈ LinearMap.range (Exterior.differential (dMinusOne e) 0)
  rw [Ideal.Quotient.eq_zero_iff_mem,← boundaries,Exterior.range_delta,LinearMap.mem_ker]
  exact (Submodule.Quotient.mk_eq_zero _).symm

def identify : (bracket e).homology 0 ≃ₗ[k] Coord e :=
  Chain.identify (bracket e) (toCoord e) (toCoord_surj e) (toCoord_kernel e)

theorem identify_cls (x : (bracket e).X 0) :
    identify e (Chain.cls (bracket e) x) = toCoord e x :=
  Chain.identify_cls _ _ _ _ x

end Ambient
end
end Commuting.Cech
