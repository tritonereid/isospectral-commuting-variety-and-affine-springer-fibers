import Commuting.Parameter.SelfDual

namespace Commuting.Ginzburg.Parameter
open CategoryTheory HomologicalComplex Module
noncomputable section
universe u
variable {D : Type u} [CommRing D] (C : Koszul.Complex D)

def boundary : neg C 1 →ₗ[D] Z C 0 :=
  (down C 0).codRestrict _ (down_up C)

abbrev Mid := ↥(Z C 0) ⧸ LinearMap.range (boundary C)

def identify : C.homology 0 ≅ ModuleCat.of D (Mid C) :=
  (homologyFunctorIso' (ModuleCat.{u} D) (ComplexShape.up ℤ) (-1) 0 1
    (by simp) (by simp)).app C ≪≫ (C.sc' (-1) 0 1).moduleCatHomologyIso

namespace Duality
variable {C} (δ : Duality C) (s : pos C 1 →ₗ[D] pos C 0)
    (hs : ∀ x, up C 0 (s (up C 0 x)) = up C 0 x)

def select : Z C 0 →ₗ[D] Z C 0 :=
  ((δ.normalized s).comp (Z C 0).subtype).codRestrict _ (by
    intro z
    change up C 0 (δ.normalized s z.val) = 0
    obtain ⟨y,hy⟩ := δ.normalized_cycle s z.val z.property
    rw [hy,map_add,down_up,add_zero]
    exact z.property)

theorem select_class (z : Z C 0) :
    (LinearMap.range (boundary C)).mkQ (δ.select s z) =
      (LinearMap.range (boundary C)).mkQ z := by
  obtain ⟨y,hy⟩ := δ.normalized_cycle s z.val z.property
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨y,Subtype.ext ?_⟩
  change down C 0 y = δ.normalized s z.val - z.val
  rw [hy,add_sub_cancel_left]

include hs in
def sectionMap : Mid C →ₗ[D] Z C 0 :=
  (LinearMap.range (boundary C)).liftQ (δ.select s) (by
    rintro z ⟨y,rfl⟩
    exact Subtype.ext (δ.normalized_boundary s hs y))

theorem section_spec : (LinearMap.range (boundary C)).mkQ.comp (δ.sectionMap s hs) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (LinearMap.range (boundary C)).mkQ_surjective x
  exact δ.select_class s z

variable (H : Positive C)
include δ H in
/-- H⁰ is a direct summand of the projective module of zero cycles. -/
theorem projective_mid : Module.Projective D (Mid C) := by
  obtain ⟨s,hs⟩ := H.partial_inverse 0
  letI := H.cycles_projective 0
  exact Module.Projective.of_split _ _ (δ.section_spec s hs)

include δ H in
theorem projective : Module.Projective D (C.homology 0) := by
  letI := δ.projective_mid H
  exact Module.Projective.of_equiv (identify C).toLinearEquiv.symm

include δ H in
theorem parameter_comparison :
    (∀ i : ℤ, i ≠ 0 → Limits.IsZero (C.homology i)) ∧
      Module.Projective D (C.homology 0) :=
  ⟨δ.concentrated H,δ.projective H⟩

end Duality
end
end Commuting.Ginzburg.Parameter
