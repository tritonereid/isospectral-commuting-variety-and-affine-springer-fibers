import Commuting.Flags.Action
import Commuting.Normalizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The quotient of the normalizer of the Cartan by its pointwise
centralizer and its faithful representation. No section of groups
is chosen. -/
namespace Commuting.Flag.Adjoint
open LieAlgebra LieModule Module
noncomputable section
variable {k L G : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Group G]
    (A : Adjoint k L G) (H : LieSubalgebra k L) [FiniteDimensional k L]

def normalizer : Subgroup G where
  carrier := {g | ∀ x ∈ H, A.act g x ∈ H}
  one_mem' := fun x h => by rwa [A.one]
  mul_mem' := by
    intro g f hg hf x hx
    rw [A.mul]
    exact hg _ (hf x hx)
  inv_mem' := by intro g h x hx; exact A.inverse_mem (S := H.toSubmodule) h hx

theorem normalizes {g : G} : g ∈ A.normalizer H ↔ ∀ x ∈ H, A.act g x ∈ H := Iff.rfl

def restrict (g : A.normalizer H) : H ≃ₗ[k] H where
  toFun x := ⟨A.act g x,g.property _ x.property⟩
  invFun x := ⟨A.act (g⁻¹).val x,(g⁻¹).property _ x.property⟩
  map_add' x y := Subtype.ext (equiv_add (A.act g) x y)
  map_smul' a x := Subtype.ext (equiv_smul (A.act g) a x)
  left_inv _ := Subtype.ext (A.inv _ _)
  right_inv _ := Subtype.ext (A.inv' _ _)

def linear : A.normalizer H →* (H ≃ₗ[k] H) where
  toFun := A.restrict H
  map_one' := LinearEquiv.ext fun _ => Subtype.ext (A.one _)
  map_mul' g f := LinearEquiv.ext fun _ => Subtype.ext (A.mul g f _)

theorem linear_apply (g : A.normalizer H) (x : H) :
    (A.linear H g x : L) = A.act g x := rfl

abbrev centralizer := (A.linear H).ker

theorem centralizes (g : A.normalizer H) :
    g ∈ A.centralizer H ↔ ∀ x : H, A.act g x = x := by
  change A.linear H g = 1 ↔ _
  exact ⟨fun h x => by rw [← A.linear_apply H,h]; rfl,
    fun h => LinearEquiv.ext fun x => Subtype.ext (h x)⟩

abbrev W := A.normalizer H ⧸ A.centralizer H

def action : A.W H →* (H ≃ₗ[k] H) :=
  QuotientGroup.lift _ (A.linear H) le_rfl

theorem action_mk (g : A.normalizer H) : A.action H g = A.linear H g := rfl

theorem faithful : Function.Injective (A.action H) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w
  induction w using QuotientGroup.induction_on with
  | _ g =>
    intro hw
    exact QuotientGroup.eq_one_iff _ |>.mpr hw

theorem realizes (w : A.W H) : ∃ g : A.normalizer H, ∀ x : H, A.act g x = A.action H w x := by
  induction w using QuotientGroup.induction_on with
  | _ g => exact ⟨g,fun _ => rfl⟩

variable [H.IsCartanSubalgebra] (D : Diagonal H)

def representatives : (A.orbit D).Representatives (A.W H) where
  action := A.action H
  ad_mul := A.mul
  realizes w := by
    obtain ⟨g,hg⟩ := A.realizes H w
    exact ⟨g,hg⟩

include D in
theorem trivial_iff [IsTriangularizable k H L] {F : L ≃ₗ[k] Dual k L}
    (B : RootPairing H F) (C : Chamber H) (g : A.normalizer H) :
    (g : G) ∈ C.subgroup A ↔ g ∈ A.centralizer H := by
  rw [centralizes]
  refine ⟨fun h x => ?_,C.centralizer_le A D g⟩
  apply sub_eq_zero.mp
  exact Submodule.disjoint_def.mp (C.disjoint B) _ (H.sub_mem (g.property _ x.property) x.property)
    (h _ (C.cartan_le x.property))

end
end Commuting.Flag.Adjoint
