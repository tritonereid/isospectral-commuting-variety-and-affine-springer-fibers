import Commuting.GlobalDual.Cocycle
import Mathlib.CategoryTheory.Localization.Linear
import Mathlib.CategoryTheory.Shift.Linear

/-! Represent dual cohomology by derived morphisms to the single
module A. The localization universe need not be the universe of A. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module DerivedCategory Ginzburg.Parameter
noncomputable section
universe u v
variable {A : Type u} [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]

scoped instance linearly : Linear A (DerivedCategory (ModuleCat.{u} A)) :=
  Localization.linear A Q (quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))

scoped instance q_linear : Functor.Linear A (Q (C := ModuleCat.{u} A)) :=
  Localization.functor_linear A Q (quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))

scoped instance shift_linear (i : ℤ) :
    Functor.Linear A (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) i) :=
  Shift.linear_of_localization A Q (quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) _

abbrev ToLine (X : Koszul.Complex A) (d : ℤ) :=
  Q.obj X ⟶ Q.obj (lineComplex A d)

variable {X Y : Koszul.Complex A} {d : ℕ}

def asArrow (X : Koszul.Complex A) (d : ℕ) :
    Z (dual X d) 0 →ₗ[A] ToLine X (-↑d) where
  toFun z := Q.map (lineMap (show Cycle X d 0 from z))
  map_add' x y := by
    change Q.map (lineMap ((show Cycle X d 0 from x) + (show Cycle X d 0 from y))) = _
    rw [lineMap_add,Q.map_add]
  map_smul' a x := by
    change Q.map (lineMap (a • (show Cycle X d 0 from x))) = _
    rw [lineMap_smul,Q.map_smul]
    rfl

variable (h : KProj X)

include h in
theorem asArrow_ker (d : ℕ) :
    LinearMap.ker (asArrow X d) = LinearMap.range (boundary (dual X d)) := by
  ext x
  exact (lineMap_zero_iff h (show Cycle X d 0 from x)).trans
    ⟨fun ⟨b,hb⟩ => ⟨b,Subtype.ext hb⟩,fun ⟨b,hb⟩ => ⟨b,congrArg Subtype.val hb⟩⟩

include h in
theorem asArrow_surjective (d : ℕ) : Function.Surjective (asArrow X d) := by
  intro z
  obtain ⟨f,rfl⟩ := h.represent z
  exact ⟨asCycle d 0 f,congrArg Q.map (lineMap_asCycle (d := d) (i := 0) f)⟩

def represent (h : KProj X) (d : ℕ) : Dzero X d ≃ₗ[A] ToLine X (-↑d) :=
  (identify (dual X d)).toLinearEquiv.trans
    ((Submodule.quotEquivOfEq _ _ (asArrow_ker h d).symm).trans
      (LinearMap.quotKerEquivOfSurjective _ (asArrow_surjective h d)))

theorem represent_class (x : Z (dual X d) 0) :
    represent h d (classMap _ x) = Q.map (lineMap (show Cycle X d 0 from x)) := by
  have he : (identify (dual X d)).toLinearEquiv (classMap _ x) =
      (LinearMap.range (boundary (dual X d))).mkQ x :=
    (identify (dual X d)).toLinearEquiv.apply_symm_apply _
  rw [represent,LinearEquiv.trans_apply,he]
  rfl

theorem represent_natural (hY : KProj Y) (f : X ⟶ Y) (z : Dzero Y d) :
    represent h d (pull f d z) = Q.map f ≫ represent hY d z := by
  obtain ⟨x,rfl⟩ := classMap_surj _ z
  let y : Z (dual X d) 0 := ⟨(pullMap f d).f 0 x.val,by
    have he := ConcreteCategory.congr_hom ((pullMap f d).comm 0 1) x.val
    change _ = (pullMap f d).f 1 (up (dual Y d) 0 x.val) at he
    rw [x.property,map_zero] at he
    exact he⟩
  change represent h d (homologyMap (pullMap f d) 0 (classMap _ x)) = _
  rw [homologyMap_class (pullMap f d) x y rfl,represent_class,represent_class,← Q.map_comp]
  apply congrArg Q.map
  apply valueAt_ext
  rw [lineMap_value]
  have hc : ∀ g : Y ⟶ lineComplex A (index d 0),
      valueAt (f ≫ g) = (valueAt g).comp (f.f (index d 0)).hom := by
    intro g
    rw [valueAt,valueAt,comp_f,Category.assoc]
    rfl
  rw [hc,lineMap_value]
  rfl

end
end Commuting.GlobalDual
