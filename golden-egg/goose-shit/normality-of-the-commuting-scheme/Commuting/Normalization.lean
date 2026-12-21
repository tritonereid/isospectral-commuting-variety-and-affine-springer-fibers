import Commuting.Ginzburg
import Commuting.PolynomialCM

namespace Commuting.Ginzburg
noncomputable section
variable {A B W F E : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group W] (σ : W →* (B ≃ₐ[A] B))
    [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra A E] [Algebra F E] [IsScalarTower A F E]
    [FiniteDimensional F E] [IsGalois F E]
    (j : B →ₐ[A] E) (hj : Function.Injective j)
    (covers : ∀ g : E ≃ₐ[F] E, ∃ w, ∀ b, g (j b) = j (σ w b))

/-- Realize the invariant ring in the original function field. -/
def intoField : invariants σ →ₐ[A] F :=
  let i := IsScalarTower.toAlgHom A F E
  (AlgEquiv.ofInjective i i.injective).symm.toAlgHom.comp
    ((j.comp (invariants σ).val).codRestrict i.range (generic_fixed σ j covers))

omit [IsFractionRing A F] in
include hj in
theorem intoField_injective : Function.Injective (intoField σ j covers) := by
  intro x y h
  let i := IsScalarTower.toAlgHom A F E
  let t := (j.comp (invariants σ).val).codRestrict i.range (generic_fixed σ j covers)
  have ht : t x = t y := (AlgEquiv.ofInjective i i.injective).symm.injective h
  exact Subtype.ext (hj (congrArg Subtype.val ht))

/-- Integral, normal intermediate rings in the original fraction field
are canonical models of the normalization. -/
def intermediate {S : Type*} [CommRing S] [Algebra A S] [Algebra.IsIntegral A S]
    [IsIntegrallyClosed S] (i : S →ₐ[A] F) (hi : Function.Injective i) :
    integralClosure A F ≃ₐ[A] S := by
  letI : Algebra S F := i.toRingHom.toAlgebra
  letI : FaithfulSMul S F := (faithfulSMul_iff_algebraMap_injective S F).mpr hi
  letI : IsScalarTower A S F := IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)
  letI : IsFractionRing S F := IsFractionRing.of_field S F (by
    intro z
    obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨algebraMap A S a, algebraMap A S b, by
      rw [← IsScalarTower.algebraMap_apply A S F, ← IsScalarTower.algebraMap_apply A S F,e]⟩)
  exact IsIntegralClosure.equiv A _ F _

variable [IsDomain B] [IsIntegrallyClosed B] [Algebra.IsIntegral A B]
include hj in
/-- Gi 1.5.1(i) for A = C[C_red], without assuming A normal. -/
def normalizationFixed : integralClosure A F ≃ₐ[A] invariants σ := by
  letI := normal_invariants σ
  letI := Algebra.IsIntegral.of_injective (invariants σ).val Subtype.val_injective
  exact intermediate (intoField σ j covers) (intoField_injective σ j hj covers)

variable [Fintype W]
def fixedSum : B →ₗ[invariants σ] invariants σ where
  __ := (sumMap σ).toAddMonoidHom
  map_smul' r x := by
    apply Subtype.ext
    change (∑ w, σ w ((r : B) * x)) = (r : B) * ∑ w, σ w x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => by rw [map_mul,r.property w])

omit [IsDomain B] [IsIntegrallyClosed B] [Algebra.IsIntegral A B] in
theorem fixed_retract (hu : IsUnit (Fintype.card W : invariants σ)) :
    ∃ p : B →ₗ[invariants σ] invariants σ,
      Function.LeftInverse p (algebraMap (invariants σ) B) := by
  obtain ⟨u,hu⟩ := hu
  let q := fixedSum σ
  have one : q 1 = (u : invariants σ) := by
    rw [hu]
    apply Subtype.ext
    change (∑ w, σ w (1 : B)) = _
    simp
  refine ⟨(↑(u⁻¹) : invariants σ) • q, ?_⟩
  intro a
  change ↑(u⁻¹) * q (algebraMap (invariants σ) B a) = a
  rw [show algebraMap (invariants σ) B a = a • (1 : B) by simp [Algebra.smul_def],
      map_smul, smul_eq_mul, one, mul_comm a, ← mul_assoc, Units.inv_mul, one_mul]

omit [IsDomain B] [IsIntegrallyClosed B] [Algebra.IsIntegral A B] in
theorem cm_fixed [IsNoetherianRing (invariants σ)]
    (hu : IsUnit (Fintype.card W : invariants σ))
    (pushforward : FullDepth (invariants σ) B) : CohenMacaulay (invariants σ) := by
  obtain ⟨p,hp⟩ := fixed_retract σ hu
  exact cm_of_retraction p hp pushforward

include covers hj in
/-- Gi 1.3.5 for the actual integral closure of A in F. -/
theorem cm_normalization [IsNoetherianRing (invariants σ)]
    (hu : IsUnit (Fintype.card W : invariants σ))
    (pushforward : FullDepth (invariants σ) B) : CohenMacaulay (integralClosure A F) :=
  CohenMacaulay.of_equiv (normalizationFixed σ j hj covers).toRingEquiv
    (cm_fixed σ hu pushforward)

end
end Commuting.Ginzburg
