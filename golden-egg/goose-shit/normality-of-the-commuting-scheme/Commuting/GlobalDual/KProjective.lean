import Commuting.GlobalDual.Reflect
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-! The localization functor on morphisms out of a bounded above
complex of projective modules: every derived morphism has a chain
representative, unique up to chain homotopy. -/
namespace Commuting.GlobalDual
open CategoryTheory DerivedCategory
noncomputable section
universe u v
variable {A : Type u} [CommRing A] [HasDerivedCategory.{v} (ModuleCat.{u} A)]
    {X Y : Koszul.Complex A}

structure KProj (X : Koszul.Complex A) : Prop where
  projective : ∀ i, Module.Projective A (X.X i)
  bounded : ∃ m : ℤ, ∀ i : ℤ, m ≤ i → Subsingleton (X.X i)

theorem map_homotopy {f g : X ⟶ Y} (h : Homotopy f g) : Q.map f = Q.map g :=
  congrArg (fun z => Qh.map z) (HomotopyCategory.eq_of_homotopy _ _ h)

namespace KProj
variable (h : KProj X)

include h in
theorem represent (a : Q.obj X ⟶ Q.obj Y) : ∃ f : X ⟶ Y, Q.map f = a := by
  obtain ⟨Y',g,s,hs,rfl⟩ := left_fac a
  letI := (isIso_Q_map_iff_quasiIso _ s).mp hs
  obtain ⟨f,⟨H⟩⟩ := lift_homotopy h.projective h.bounded s g
  exact ⟨f,by rw [← map_homotopy H,Q.map_comp,Category.assoc,IsIso.hom_inv_id,Category.comp_id]⟩

include h in
theorem homotopic {f g : X ⟶ Y} (he : Q.map f = Q.map g) : Nonempty (Homotopy f g) := by
  let π := HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ)
  obtain ⟨V,s,hs,hfg⟩ := (MorphismProperty.map_eq_iff_postcomp Qh
    (HomotopyCategory.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (π.map f) (π.map g)).mp he
  obtain ⟨V,rfl⟩ := HomotopyCategory.quotient_obj_surjective V
  obtain ⟨s,rfl⟩ := π.map_surjective s
  rw [← isIso_Qh_map_iff] at hs
  letI := (isIso_Q_map_iff_quasiIso _ s).mp hs
  rw [← π.map_comp,← π.map_comp] at hfg
  exact reflect_homotopy h.projective h.bounded s f g (HomotopyCategory.homotopyOfEq _ _ hfg)

end KProj
end
end Commuting.GlobalDual
