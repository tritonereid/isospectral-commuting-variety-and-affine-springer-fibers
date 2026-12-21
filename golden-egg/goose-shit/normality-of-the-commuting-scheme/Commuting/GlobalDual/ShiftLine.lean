import Commuting.GlobalDual.Represent

/-! Shifting the source of the representable functor, with explicit
naturality for multiplication operators. -/
namespace Commuting.GlobalDual
open CategoryTheory DerivedCategory
noncomputable section
universe u v
variable {A : Type u} [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]

abbrev LineObj (A : Type u) [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]
    (i : ℤ) := Q.obj (lineComplex A i)

variable (W : DerivedCategory (ModuleCat.{u} A)) (r : ℤ) {d i : ℤ} (he : r + d = i)

def targetShift (he : r + d = i) : (LineObj A i)⟦r⟧ ≅ LineObj A d :=
  ((singleFunctors (ModuleCat.{u} A)).shiftIso r d i he).app (ModuleCat.of A A)

def shiftLine (he : r + d = i) :
    (W ⟶ LineObj A i) ≃ₗ[A] (W⟦r⟧ ⟶ LineObj A d) :=
  let F := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) r
  let I := targetShift (A := A) r he
  LinearEquiv.ofBijective
    { toFun := fun f => F.map f ≫ I.hom
      map_add' := fun x y => by rw [F.map_add,Preadditive.add_comp]
      map_smul' := fun a x => by rw [F.map_smul,Linear.smul_comp]; rfl }
    (by
      constructor
      · intro x y h
        exact F.map_injective ((cancel_mono I.hom).mp h)
      · intro f
        obtain ⟨g,hg⟩ := F.map_surjective (f ≫ I.inv)
        exact ⟨g,by change F.map g ≫ I.hom = f; rw [hg,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩)

theorem shift_natural {V : DerivedCategory (ModuleCat.{u} A)}
    (f : V ⟶ W) (z : W ⟶ LineObj A i) :
    shiftLine V r he (f ≫ z) = f⟦r⟧' ≫ shiftLine W r he z := by
  change (shiftFunctor _ r).map (f ≫ z) ≫ _ =
    _ ≫ (shiftFunctor _ r).map z ≫ _
  rw [Functor.map_comp,Category.assoc]

theorem shifted_zero (h : Subsingleton (W ⟶ LineObj A i)) (he : r + d = i) :
    Subsingleton (W⟦r⟧ ⟶ LineObj A d) :=
  (shiftLine W r he).symm.injective.subsingleton

end
end Commuting.GlobalDual
