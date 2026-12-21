import Commuting.V2.Stacks

/-! The proper-duality comparison. The object on the left is the
pushforward of the *local* derived Hom. Its identification with the
original Koszul complex is a separate input to the lemma below. -/
namespace Commuting.V2
open CategoryTheory DerivedCategory GlobalDual FibreModel
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
variable {A R : Type u} [CommRing A] [CommRing R] (θ : A →+* R)
    (B H : Koszul.Complex R) {X : Koszul.Complex A} (y : X ⟶ via θ B) (d : ℕ)

/-- Stacks 0GEW and naturality for multiplication. The complex H
will be the totalization of Hom(B, μ!O[d]) on the frame nerve. -/
structure Comparison where
  iso : Q.obj (via θ H) ≅ Q.obj (dual X d)
  natural : ∀ z : R, ∀ u : X ⟶ X,
    Q.map u ≫ Q.map y = Q.map y ≫ Q.map (weight θ B z) →
    Q.map (weight θ H z) ≫ iso.hom = iso.hom ≫ Q.map (dualAction u d)

variable {θ B H y d}

def Comparison.apply [QuasiIso y] (D : Comparison θ B H y d) (pair : B ≅ H) :
    ProperDuality θ B y d where
  iso := asIso (Q.map y) ≪≫ Q.mapIso ((changeBase θ).mapIso pair) ≪≫ D.iso
  natural z u h := by
    simp only [Iso.trans_hom,asIso_hom,Functor.mapIso_hom]
    have hm := congrArg Q.map (weight_natural θ z pair.hom)
    rw [Q.map_comp,Q.map_comp] at hm
    rw [← Category.assoc,h,Category.assoc,← Category.assoc (Q.map (weight θ B z)),
      hm,Category.assoc,D.natural z u h,Category.assoc,Category.assoc]

end
end Commuting.V2
