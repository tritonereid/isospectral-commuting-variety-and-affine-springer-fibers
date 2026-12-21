import Commuting.Parameter.Comparison
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! The parameter-ring argument can be run on a projective model,
without requiring the given affine flag complex itself to be termwise
projective over the parameter ring. -/
namespace Commuting.Ginzburg.Parameter
open CategoryTheory
noncomputable section
universe u
variable {D A R S : Type u} [CommRing D] [CommRing A] [CommRing R] [CommRing S]
    [Algebra D A] [Algebra A S] [Algebra D S] [IsScalarTower D A S]

/-- A projective model after restriction along a finite projection
of the support. The comparison must be established in all degrees. -/
structure Resolution (D : Type u) [CommRing D] [Algebra D A]
    (N : Koszul.Complex A) where
  C : Koszul.Complex D
  bounded : ∃ m : ℕ, ∀ n ≥ m, Subsingleton (pos C n)
  projective : ∀ n, Module.Projective D (pos C n)
  dual : Duality C
  compare : ∀ i, (ModuleCat.restrictScalars (algebraMap D A)).obj (N.homology i) ≅ C.homology i

namespace Resolution
variable {N : Koszul.Complex A} (E : Resolution D N)

theorem isZero_iff (i : ℤ) : Limits.IsZero (N.homology i) ↔ Limits.IsZero (E.C.homology i) := by
  let f := (E.compare i).toLinearEquiv
  constructor
  · intro h
    have hh := ModuleCat.subsingleton_of_isZero h
    haveI : Subsingleton ((ModuleCat.restrictScalars (algebraMap D A)).obj (N.homology i)) := hh
    haveI := f.surjective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  · intro h
    haveI := ModuleCat.subsingleton_of_isZero h
    haveI : Subsingleton (N.homology i) := f.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

variable (positive : ∀ i : ℤ, 0 < i → Limits.IsZero (N.homology i))
    (id₀ : N.homology 0 ≅ ModuleCat.of A S)

def toPositive : Positive E.C :=
  ⟨E.bounded,E.projective,fun i hi => (E.isZero_iff i).mp (positive i hi)⟩

def lowered (D A S : Type u) [CommRing D] [CommRing A] [CommRing S]
    [Algebra D A] [Algebra A S] [Algebra D S] [IsScalarTower D A S] :
    (ModuleCat.restrictScalars (algebraMap D A)).obj (ModuleCat.of A S) ≅ ModuleCat.of D S :=
  have h : ∀ (d : D) (x : S), (algebraMap D A d) • x = d • x :=
    fun d x => IsScalarTower.algebraMap_smul A d x
  let W := (ModuleCat.restrictScalars (algebraMap D A)).obj (ModuleCat.of A S)
  LinearEquiv.toModuleIso (X₁ := W) (X₂ := S) {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun d x => h d x }

def toModel : Model D S where
  C := E.C
  positive := E.toPositive positive
  dual := E.dual
  identify := (E.compare 0).symm ≪≫
    (ModuleCat.restrictScalars (algebraMap D A)).mapIso id₀ ≪≫ lowered D A S

def concentrated : Concentrated N S where
  vanish i hi := (E.isZero_iff i).mpr (E.dual.concentrated (E.toPositive positive) i hi)
  identify := id₀

variable [Algebra A R] [Algebra D R] [Algebra R S]
    [IsScalarTower D R S] [IsScalarTower A R S] [Module.Finite D R]
    [IsDomain R] [IsNoetherianRing R] [Module.Finite R S] [Nontrivial S]

include E positive id₀ in
/-- Gi 4.5.3 on the original affine complex. Full depth of the
degree-zero algebra and negative vanishing are both conclusions. -/
theorem comparison (cm : CohenMacaulay D) (good : NormalInCodimOne R)
    (bir : Birational (algebraMap R S)) :
    (∀ i : ℤ, i ≠ 0 → Limits.IsZero (N.homology i)) ∧
    Nonempty (N.homology 0 ≅ ModuleCat.of A (Normalize.Ring R)) ∧
    Nonempty (S ≃ₐ[R] Normalize.Ring R) ∧ LocalCM (Normalize.Ring R) := by
  have q := affine453 (E.concentrated positive id₀)
    ((E.toModel positive id₀).rankOne cm good bir)
  exact ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.to_local⟩

end Resolution
end
end Commuting.Ginzburg.Parameter
