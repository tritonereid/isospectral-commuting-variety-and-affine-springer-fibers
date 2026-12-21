import Commuting.GlobalDual.Operators

/-! The action on cycle classes agrees with the canonical homology
map. This permits passage of a multiplication action through a
quasi-isomorphism, using any lift up to homotopy. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Ginzburg.Parameter
noncomputable section
universe u
variable {A : Type u} [CommRing A]

theorem short_classes {X Y : ShortComplex (ModuleCat.{u} A)}
    (f : X ⟶ Y) (x : LinearMap.ker X.g.hom) (y : LinearMap.ker Y.g.hom)
    (h : f.τ₂ x.val = y.val) :
    ShortComplex.homologyMap f (X.moduleCatHomologyIso.inv (X.moduleCatLeftHomologyData.π x)) =
      Y.moduleCatHomologyIso.inv (Y.moduleCatLeftHomologyData.π y) := by
  let m := ShortComplex.leftHomologyMapData f X.moduleCatLeftHomologyData
    Y.moduleCatLeftHomologyData
  have he : m.φK x = y := Subtype.ext
    ((ConcreteCategory.congr_hom m.commi x).trans h)
  have hc : m.φH (X.moduleCatLeftHomologyData.π x) = Y.moduleCatLeftHomologyData.π y := by
    rw [← he]
    exact ConcreteCategory.congr_hom m.commπ x
  have hn : X.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap f =
      m.φH ≫ Y.moduleCatHomologyIso.inv := by
    rw [m.homologyMap_eq]
    exact Iso.inv_hom_id_assoc _ _
  rw [← hc]
  exact ConcreteCategory.congr_hom hn _

variable {X Y : Koszul.Complex A}

theorem homologyMap_class (f : X ⟶ Y) (x : Z X 0) (y : Z Y 0) (h : f.f 0 x.val = y.val) :
    homologyMap f 0 (classMap X x) = classMap Y y := by
  let E := homologyFunctorIso' (ModuleCat.{u} A) (ComplexShape.up ℤ) (-1) 0 1
    (by simp) (by simp)
  let q := (shortComplexFunctor' (ModuleCat.{u} A) (ComplexShape.up ℤ) (-1) 0 1).map f
  have he : ShortComplex.homologyMap q ≫ E.inv.app Y = E.inv.app X ≫ homologyMap f 0 :=
    E.inv.naturality f
  let s := X.sc' (-1) 0 1
  let t := Y.sc' (-1) 0 1
  have eq : homologyMap f 0 (classMap X x) =
      E.inv.app Y (ShortComplex.homologyMap q
        (s.moduleCatHomologyIso.inv (s.moduleCatLeftHomologyData.π x))) :=
    (ConcreteCategory.congr_hom he _).symm
  rw [eq,short_classes q x y h]
  rfl

theorem class_act (u : X ⟶ X) (x : Z X 0) :
    classMap X (act u x) = homologyMap u 0 (classMap X x) :=
  (homologyMap_class u x _ rfl).symm

variable {T : Type u} [CommRing T] [Algebra A T] {t : T}

theorem multiplies_iff (J : X.homology 0 ≃ₗ[A] T) (u : X ⟶ X) :
    Multiplies J u t ↔ ∀ x, J (homologyMap u 0 x) = t * J x := by
  constructor
  · intro h x
    obtain ⟨z,rfl⟩ := classMap_surj X x
    rw [← class_act]
    exact h z
  · intro h x
    rw [class_act]
    exact h _

theorem Multiplies.replace {J : X.homology 0 ≃ₗ[A] T} {K : Y.homology 0 ≃ₗ[A] T}
    {u : X ⟶ X} {v : Y ⟶ Y} {f : X ⟶ Y}
    (h : Multiplies K v t) (he : ∀ x, K (homologyMap f 0 x) = J x)
    (hv : Homotopy (u ≫ f) (f ≫ v)) :
    Multiplies J u t := by
  rw [multiplies_iff] at h ⊢
  intro x
  have hc := hv.homologyMap_eq 0
  rw [homologyMap_comp,homologyMap_comp] at hc
  rw [← he,← he]
  exact (congrArg K (ConcreteCategory.congr_hom hc x)).trans (h _)

end
end Commuting.GlobalDual
