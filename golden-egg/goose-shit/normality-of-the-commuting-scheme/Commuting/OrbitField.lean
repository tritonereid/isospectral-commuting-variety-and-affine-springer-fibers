import Commuting.OrbitPolynomial
import Commuting.Weyl
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral

/-!
Generic descent from the two-coordinate orbit calculation, without
postulating that the generic projection is a Galois cover.
-/

namespace Commuting.Pencil
noncomputable section
variable {k V A R W : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [CommRing A] [CommRing R] [Algebra k R] [Group W] [Fintype W] [IsDomain R]
    {σ : W →* (R ≃+* R)} {f : A →+* R}
    (H : Pencil f σ k V)

include H in
/-- Agreement on the base forces two embeddings of the function field
to be related by a *single* element of W. -/
theorem conjugate_field {E : Type*} [Field E] (j j' : FractionRing R →+* E)
    (eq : ∀ a, j (algebraMap R _ (f a)) = j' (algebraMap R _ (f a))) :
    ∃ w, ∀ x, j' x = j (Normalize.fieldLift (σ w) x) := by
  obtain ⟨w,hw⟩ := H.conjugate (j.comp (algebraMap R _)) (j'.comp (algebraMap R _))
    (RingHom.ext eq)
  have he : j' = j.comp (Normalize.fieldLift (σ w)).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := R)
    intro a
    change _ = j (Normalize.fieldLift (σ w) _)
    rw [Normalize.on_base]
    exact hw a
  exact ⟨w,fun x => DFunLike.congr_fun he x⟩

section Field
variable [Algebra A R] [IsDomain A]
    [t₁ : IsScalarTower A R (FractionRing R)]
    (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F (FractionRing R)] [t₂ : IsScalarTower A F (FractionRing R)] [CharZero F]
    (P : Pencil (algebraMap A R) σ k V)

include P t₁ t₂ in
omit [IsDomain A] [IsFractionRing A F] in
theorem fixed_in_field (z : FractionRing R)
    (hz : ∀ w, Normalize.fieldLift (σ w) z = z) :
    ∃ x : F, algebraMap F (FractionRing R) x = z := by
  letI := P.integral
  letI := isAlgebraic_of_isFractionRing (R := A) (S := R) F (FractionRing R)
  let E := AlgebraicClosure F
  let j : FractionRing R →ₐ[F] E := IsAlgClosed.lift
  haveI : IsGalois F E := ⟨⟩
  have h : j z ∈ (⊥ : IntermediateField F E) := by
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    intro g _
    have he : ∀ a, j (algebraMap R _ (algebraMap A R a)) =
        g (j (algebraMap R _ (algebraMap A R a))) := by
      intro a
      rw [← IsScalarTower.algebraMap_apply A R (FractionRing R),
        IsScalarTower.algebraMap_apply A F (FractionRing R), j.commutes, g.commutes]
    obtain ⟨w,hw⟩ := P.conjugate_field j.toRingHom (g.toRingHom.comp j.toRingHom) he
    change g (j z) = j z
    exact (hw z).trans (congrArg j (hz w))
  obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp h
  exact ⟨x,j.injective ((j.commutes x).trans hx)⟩
end Field

include H in
theorem denominators [CharZero k] (inj : Function.Injective f)
    (z : Normalize.Ring R) (hz : ∀ w, Normalize.action σ w z = z) :
    ∃ a c : A, a ≠ 0 ∧ algebraMap R (Normalize.Ring R) (f a) * z =
      algebraMap R (Normalize.Ring R) (f c) := by
  letI : IsDomain A := inj.isDomain f
  letI : Algebra A R := f.toAlgebra
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap k R).injective
  letI : CharZero A := f.charZero
  letI : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A _)
  let L := FractionRing R
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A R L]
    exact (IsFractionRing.injective R L).comp inj
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinj
  letI : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  have Q : Pencil (algebraMap A R) σ k V := H
  obtain ⟨x,hx⟩ := Q.fixed_in_field (FractionRing A) z
    (fun w => congrArg Subtype.val (hz w))
  obtain ⟨c,a,ha,he⟩ := IsFractionRing.div_surjective (A := A) x
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp ha
  have he' := (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr hn)).mp he
  refine ⟨a,c,hn,Subtype.ext ?_⟩
  change algebraMap R L (algebraMap A R a) * z.val = algebraMap R L (algebraMap A R c)
  rw [← IsScalarTower.algebraMap_apply A R L, ← IsScalarTower.algebraMap_apply A R L,
    IsScalarTower.algebraMap_apply A (FractionRing A) L,
    IsScalarTower.algebraMap_apply A (FractionRing A) L,← hx,he',map_mul,mul_comm]

end
end Commuting.Pencil
