import Commuting.Parameter.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Elementary representatives for surjectivity on cohomology.
The modules can have arbitrary rank. -/
namespace Commuting.GlobalDual
open CategoryTheory HomologicalComplex Module Ginzburg.Parameter
noncomputable section
universe u
variable {A : Type u} [CommRing A]

theorem short_surj {X Y : ShortComplex (ModuleCat.{u} A)} (f : X ⟶ Y)
    (hf : ShortComplex.QuasiIso f) (y : Y.X₂) (hy : Y.g y = 0) :
    ∃ x : X.X₂, X.g x = 0 ∧ ∃ b : Y.X₁, f.τ₂ x - y = Y.f b := by
  let m := ShortComplex.leftHomologyMapData f X.moduleCatLeftHomologyData
    Y.moduleCatLeftHomologyData
  haveI : IsIso m.φH := m.quasiIso_iff.mp hf
  let z : LinearMap.ker Y.g.hom := ⟨y,hy⟩
  obtain ⟨t,ht⟩ := (ModuleCat.epi_iff_surjective m.φH).mp inferInstance
    (Y.moduleCatLeftHomologyData.π z)
  obtain ⟨x,rfl⟩ := (LinearMap.range X.moduleCatToCycles).mkQ_surjective t
  have eq : (LinearMap.range Y.moduleCatToCycles).mkQ (m.φK x) =
      (LinearMap.range Y.moduleCatToCycles).mkQ z :=
    (ConcreteCategory.congr_hom m.commπ x).symm.trans ht
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at eq
  obtain ⟨b,hb⟩ := eq
  refine ⟨x.val,x.property,b,?_⟩
  have he : (m.φK x).val = f.τ₂ x.val := ConcreteCategory.congr_hom m.commi x
  rw [← he]
  exact (congrArg Subtype.val hb).symm

theorem cycle_surj {X Y : Koszul.Complex A} (f : X ⟶ Y)
    [QuasiIsoAt f 0] (y : pos Y 0) (hy : up Y 0 y = 0) :
    ∃ x : pos X 0, up X 0 x = 0 ∧ ∃ b : neg Y 1, f.f 0 x - y = down Y 0 b := by
  have h := (quasiIsoAt_iff' f (-1) 0 1 (by simp) (by simp)).mp inferInstance
  exact short_surj _ h y hy

/-- The class of an actual cocycle, in the homology object used by mathlib. -/
def classMap (Y : Koszul.Complex A) : Z Y 0 →ₗ[A] Y.homology 0 :=
  (identify Y).inv.hom.comp (LinearMap.range (boundary Y)).mkQ

theorem classMap_surj (Y : Koszul.Complex A) : Function.Surjective (classMap Y) :=
  (identify Y).symm.toLinearEquiv.surjective.comp (LinearMap.range (boundary Y)).mkQ_surjective

theorem classMap_boundary (Y : Koszul.Complex A) (y : neg Y 1) : classMap Y (boundary Y y) = 0 := by
  rw [classMap,LinearMap.comp_apply,Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _),map_zero]

end
end Commuting.GlobalDual
