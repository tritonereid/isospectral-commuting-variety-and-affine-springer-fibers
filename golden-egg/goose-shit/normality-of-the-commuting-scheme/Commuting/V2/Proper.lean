import Commuting.V2.Tag
import Commuting.V2.Pair

/-! The instance of Tag 0GEW used for a proper projection to an
affine base. Both sides use the same coordinates and the ordinary
Koszul differential. The local-to-global comparison is the input.
The exterior identification is proved independently. -/
namespace Commuting.V2
open CategoryTheory DerivedCategory GlobalDual FibreModel
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
variable {A R k M Z : Type u} [CommRing A] [CommRing R] [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
    {S : Nerve k R} (B : Bundle S M) (L : Twist B Z) (θ : A →+* R) (d m : ℕ)

/-- Proper duality in coordinates, for any bounded perfect representative
of Rμ*B. No wedge pairing, self-duality, or restriction map occurs here. -/
def Tag0GEW : Prop :=
  ∀ H : RelativeHom B L m, ∀ (Y : Koszul.Complex A) (y : Y ⟶ via θ B.total),
    GlobalDual.Perfect Y → KProj Y → QuasiIso y →
    Nonempty (Comparison θ B.total H.complex y d)

variable {B L θ d m} {Y : Koszul.Complex A} {P : Koszul.Complex R}

theorem Tag0GEW.pairing (h : Tag0GEW B L θ d m)
    (O : Orientation k M Z m) (hc : O.Compatible B L) (a : P ≅ B.total)
    (y : Y ⟶ via θ P) [QuasiIso y] (hp : GlobalDual.Perfect Y) (kp : KProj Y) :
    Nonempty (ProperDuality θ P y d) := by
  let b := (changeBase θ).mapIso a
  let y' := y ≫ b.hom
  haveI : QuasiIso y' := by unfold y'; infer_instance
  obtain ⟨D⟩ := h (Orientation.relative hc) Y y' hp kp inferInstance
  let E := D.apply (Orientation.wedgeIso hc)
  refine ⟨⟨E.iso,?_⟩⟩
  intro z u hu
  apply E.natural z u
  have hm := congrArg Q.map (weight_natural θ z a.hom)
  rw [Q.map_comp,Q.map_comp] at hm
  change Q.map u ≫ Q.map (y ≫ (changeBase θ).map a.hom) =
    Q.map (y ≫ (changeBase θ).map a.hom) ≫ _
  rw [Q.map_comp,← Category.assoc,hu,Category.assoc,hm,Category.assoc]

end
end Commuting.V2
