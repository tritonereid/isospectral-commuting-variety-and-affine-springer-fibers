import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
open DirectSum
namespace Commuting
noncomputable section
variable {R S ι : Type*} [CommRing R] [SetLike S R] [AddSubgroupClass S R]
    [AddMonoid ι] [DecidableEq ι] (D : ι → S) [GradedRing D] (I : Ideal R)

def quotientPiece (i : ι) : AddSubgroup (R ⧸ I) where
  carrier := {y | ∃ x ∈ D i, Ideal.Quotient.mk I x = y}
  zero_mem' := ⟨0,zero_mem _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,add_mem hx hy,map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,neg_mem hx,map_neg _ _⟩

def pieceMap (i : ι) : D i →+ quotientPiece D I i where
  toFun x := ⟨Ideal.Quotient.mk I x, x, x.property, rfl⟩
  map_zero' := Subtype.ext (map_zero (Ideal.Quotient.mk I))
  map_add' x y := Subtype.ext (map_add (Ideal.Quotient.mk I) (x : R) (y : R))

variable (h : I.IsHomogeneous D)
def quotientDecompose (h : I.IsHomogeneous D) : (R ⧸ I) →+ ⨁ i, quotientPiece D I i :=
  QuotientAddGroup.lift I.toAddSubgroup
    ((DirectSum.map (pieceMap D I)).comp (decomposeAddEquiv D).toAddMonoidHom) (by
      intro x hx
      change DirectSum.map _ (decompose D x) = 0
      ext i
      rw [DirectSum.map_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i hx))

theorem quotientDecompose_mk {i} {x : R} (hx : x ∈ D i) :
    quotientDecompose D I h (Ideal.Quotient.mk I x) =
      DirectSum.of (fun j => quotientPiece D I j) i (pieceMap D I i ⟨x,hx⟩) := by
  change DirectSum.map _ (decompose D x) = _
  rw [decompose_of_mem D hx, DirectSum.map_of]

def quotientGrading (h : I.IsHomogeneous D) : GradedRing (quotientPiece D I) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one _⟩
  mul_mem := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y, SetLike.GradedMul.mul_mem hx hy, map_mul _ _ _⟩
  toDecomposition := DirectSum.Decomposition.ofAddHom _ (quotientDecompose D I h) (by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction y using DirectSum.Decomposition.inductionOn D with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | homogeneous a =>
      rw [AddMonoidHom.comp_apply, quotientDecompose_mk D I h a.property,
        DirectSum.coeAddMonoidHom_of]
      rfl) (by
    apply DirectSum.addHom_ext
    rintro i ⟨_, x,hx,rfl⟩
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    exact quotientDecompose_mk D I h hx)
end
end Commuting
