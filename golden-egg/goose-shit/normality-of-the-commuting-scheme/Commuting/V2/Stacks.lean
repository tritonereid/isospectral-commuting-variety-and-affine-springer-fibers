import Commuting.GlobalDual.Base
import Commuting.GlobalDual.KProjective

/-! Application of proper duality to a locally paired complex, with
the pairing already used to identify the local dual.  The naturality
square is in the derived category.  Its chain representative, the
quasi-isomorphism and the homotopies are constructed below. -/
namespace Commuting.V2
open CategoryTheory DerivedCategory GlobalDual FibreModel
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
variable {A R : Type u} [CommRing A] [CommRing R] (θ : A →+* R)
    (B : Koszul.Complex R) {X : Koszul.Complex A} (y : X ⟶ via θ B) (d : ℕ)

/-- Specialization of the duality isomorphism and functoriality
to multiplication by functions on the marked affine space. -/
structure ProperDuality where
  iso : Q.obj X ≅ Q.obj (dual X d)
  natural : ∀ z : R, ∀ u : X ⟶ X,
    Q.map u ≫ Q.map y = Q.map y ≫ Q.map (weight θ B z) →
    Q.map u ≫ iso.hom = iso.hom ≫ Q.map (dualAction u d)

namespace ProperDuality
variable {θ B y d} (D : ProperDuality θ B y d) (h : KProj X)

include D h in
theorem realize :
    ∃ P : X ⟶ dual X d, QuasiIso P ∧ ∀ z : R, ∀ u : X ⟶ X,
      Homotopy (u ≫ y) (y ≫ weight θ B z) →
      Nonempty (Homotopy (u ≫ P) (P ≫ dualAction u d)) := by
  obtain ⟨P,hP⟩ := h.represent D.iso.hom
  refine ⟨P,(isIso_Q_map_iff_quasiIso _ P).mp ?_,?_⟩
  · rw [hP]
    infer_instance
  intro z u hu
  apply h.homotopic
  rw [Q.map_comp,Q.map_comp,hP]
  apply D.natural z
  rw [← Q.map_comp,← Q.map_comp]
  exact map_homotopy hu

end ProperDuality
end
end Commuting.V2
