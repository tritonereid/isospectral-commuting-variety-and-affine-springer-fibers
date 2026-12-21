import Commuting.GlobalDual.KProjective
import Commuting.GlobalDual.DualClasses

/-! Single-degree targets. A functional on a complex annihilating
incoming boundaries gives a morphism to such a target; its class
vanishes exactly when the functional factors through the outgoing
differential. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module DerivedCategory
noncomputable section
universe u v
variable {A : Type u} [CommRing A] {X : Koszul.Complex A} {t n : ℤ}

abbrev lineComplex (A : Type u) [CommRing A] (t : ℤ) : Koszul.Complex A :=
  (single (ModuleCat.{u} A) (ComplexShape.up ℤ) t).obj (ModuleCat.of A A)

abbrev lineIso (A : Type u) [CommRing A] (t : ℤ) :
    (lineComplex A t).X t ≅ ModuleCat.of A A :=
  singleObjXSelf (ComplexShape.up ℤ) t _

def valueAt (f : X ⟶ lineComplex A t) : Dual A (X.X t) :=
  (f.f t ≫ (lineIso A t).hom).hom

theorem valueAt_ext {f g : X ⟶ lineComplex A t} (h : valueAt f = valueAt g) : f = g :=
  to_single_hom_ext ((cancel_mono (lineIso A t).hom).mp (ModuleCat.hom_ext h))

theorem valueAt_zero (f : X ⟶ lineComplex A t) (i : ℤ) (x : X.X i) :
    valueAt f (X.d i t x) = 0 := by
  have he : X.d i t ≫ f.f t = 0 := by rw [← f.comm,single_obj_d,Limits.comp_zero]
  exact ConcreteCategory.congr_hom (show X.d i t ≫ f.f t ≫ (lineIso A t).hom = 0 by
    rw [← Category.assoc,he,Limits.zero_comp]) x

theorem homotopic_iff (f : X ⟶ lineComplex A t) (hn : t + 1 = n) :
    Nonempty (Homotopy f 0) ↔ ∃ c : Dual A (X.X n), valueAt f = c.comp (X.d t n).hom := by
  constructor
  · rintro ⟨h⟩
    refine ⟨(h.hom n t ≫ (lineIso A t).hom).hom,?_⟩
    have he := h.comm t
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel t n from hn),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (t-1) t by simp),
      single_obj_d,Limits.comp_zero,zero_f_apply,add_zero,add_zero] at he
    rw [valueAt,he,Category.assoc]
    rfl
  · rintro ⟨c,hc⟩
    let Y := lineComplex A t
    let H : ∀ i j, X.X i ⟶ Y.X j := fun i j =>
      if hi : i = n then if hj : j = t then
        (X.XIsoOfEq hi).hom ≫ ModuleCat.ofHom c ≫ (lineIso A t).inv ≫ (Y.XIsoOfEq hj).inv
      else 0 else 0
    refine ⟨⟨H,?_,?_⟩⟩
    · intro i j hij
      dsimp only [H]
      split_ifs with hi hj
      · subst i j; exact (hij hn).elim
      · rfl
      · rfl
    · intro i
      by_cases hi : i = t
      · subst i
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel t n from hn),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (t-1) t by simp),
          single_obj_d,Limits.comp_zero,zero_f_apply,add_zero,add_zero]
        have hh : H n t = ModuleCat.ofHom c ≫ (lineIso A t).inv := by
          unfold H
          rw [dif_pos rfl,dif_pos rfl,XIsoOfEq_rfl,XIsoOfEq_rfl]
          simp [Y]
        rw [hh]
        apply (cancel_mono (lineIso A t).hom).mp
        rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
        exact ModuleCat.hom_ext hc
      · exact (isZero_single_obj_X (ComplexShape.up ℤ) t _ i hi).eq_of_tgt _ _

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)]

theorem derived_zero_iff (hp : KProj X) (f : X ⟶ lineComplex A t) (hn : t + 1 = n) :
    Q.map f = 0 ↔ ∃ c : Dual A (X.X n), valueAt f = c.comp (X.d t n).hom := by
  rw [← homotopic_iff f hn,← Q.map_zero]
  exact ⟨hp.homotopic,fun ⟨h⟩ => map_homotopy h⟩

end
end Commuting.GlobalDual
