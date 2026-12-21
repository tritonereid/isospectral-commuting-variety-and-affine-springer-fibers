import Commuting.Filtration
import Commuting.BigEquiv
import Mathlib.Algebra.Category.ModuleCat.Abelian

namespace Commuting
open CategoryTheory HomologicalComplex
noncomputable section
universe u v
variable {R A B C G : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  (D : ℕ × ℕ → AddSubgroup A) (E : ℕ × ℕ → AddSubgroup B)
  [GradedRing D] [GradedRing E] (s : G → A ≃ₐ[R] A) (t : G → B ≃ₐ[R] B)

/-- Bigraded and equivariant comparison with a specified forward map. -/
structure Comparison (f : A →ₐ[R] B) where
  equiv : A ≃ₐ[R] B
  forward : ∀ x, equiv x = f x
  degree : ∀ i x, equiv x ∈ E i ↔ x ∈ D i
  equivariant : ∀ g x, equiv (s g x) = t g (equiv x)

variable {V : Type v} [Category V] [Abelian V]
variable (N : CochainComplex (ModuleCat.{u} R) ℤ)
  (q : N ⟶ (single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R B)) [QuasiIso q]
  (identify : ModuleCat.of R A ≅ N.homology 0)
  (φ : A →ₐ[R] B)
  (underlying : ∀ x : A, φ x = (identify ≪≫ gi453_zero q).hom x)
  (graded : ∀ i x, x ∈ D i → φ x ∈ E i)
  (commutes : ∀ g x, φ (s g x) = t g (φ x))

include underlying graded commutes in
/-- Gi 4.5.3: the affine DG comparison of 4.5.2 gives both vanishing and
a bigraded equivariant algebra equivalence. The compatibility data are
those of the induced algebra morphism, with no bijectivity assumed. -/
theorem gi453 :
    (∀ i : ℤ, i ≠ 0 → Limits.IsZero (N.homology i)) ∧
    Nonempty (Comparison D E s t φ) := by
  have hb : Function.Bijective φ := by
    have he : (φ : A → B) = (identify ≪≫ gi453_zero q).toLinearEquiv := funext underlying
    rw [he]
    exact LinearEquiv.bijective _
  exact ⟨gi453_vanish q, ⟨⟨AlgEquiv.ofBijective φ hb, fun _ => rfl,
    reflect_degree D E φ.toRingHom hb.1 graded,commutes⟩⟩⟩

variable (F : FlagFiltration N) (Z : ℕ × ℕ → AddSubgroup C) [GradedRing Z]
    (r : G → C ≃ₐ[R] C) (ψ : C →ₐ[R] A)
    (idC : ModuleCat.of R C ≅ (F.J 0).homology 0)
    (underlyingC : ∀ x : C, φ (ψ x) = (idC ≪≫ F.lemmaOne q).hom x)
    (gradedC : ∀ i x, x ∈ Z i → ψ x ∈ D i)
    (commutesC : ∀ g x, ψ (r g x) = s g (ψ x))

include underlying graded commutes underlyingC gradedC commutesC in
theorem lemmaOne_algebra : Nonempty (Comparison Z D r s ψ) ∧
    Nonempty (Comparison Z E r t (φ.comp ψ)) := by
  obtain ⟨_,⟨f⟩⟩ := gi453 D E s t N q identify φ underlying graded commutes
  have hb : Function.Bijective (φ.comp ψ) := by
    have he : (φ.comp ψ : C → B) = (idC ≪≫ F.lemmaOne q).toLinearEquiv := funext underlyingC
    rw [he]
    exact LinearEquiv.bijective _
  let g := AlgEquiv.ofBijective (φ.comp ψ) hb
  have he : ∀ x, f.equiv.symm (g x) = ψ x := fun x =>
    f.equiv.symm_apply_eq.mpr (f.forward _).symm
  have bij : Function.Bijective ψ := by
    rw [show (ψ : C → A) = ⇑(g.trans f.equiv.symm) from (funext he).symm]
    exact AlgEquiv.bijective _
  exact ⟨⟨⟨AlgEquiv.ofBijective ψ bij,fun _ => rfl,
    reflect_degree Z D ψ.toRingHom bij.1 gradedC,commutesC⟩⟩,
    ⟨⟨g, fun _ => rfl,
      reflect_degree Z E (φ.comp ψ).toRingHom hb.1
        (fun i x h => graded i _ (gradedC i x h)),
      fun a x => by change φ (ψ (r a x)) = t a (φ (ψ x)); rw [commutesC,commutes]⟩⟩⟩
end
end Commuting
