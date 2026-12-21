import Commuting.GlobalDual.Marking

namespace Commuting.GlobalDual
open CategoryTheory Module
noncomputable section
universe u
variable {k L ι G T N : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] (e : Basis ι k L) (O : OrbitData k L G)
    [CommRing T] [Algebra (Ambient ι k) T] [Algebra (O.imageRing e) T]
attribute [local instance] Paper.ambientImage
variable [IsScalarTower (Ambient ι k) (O.imageRing e) T]
    [CommRing N] [Algebra (O.imageRing e) N] [Algebra (Coord e) N]
    (h : ∀ c, algebraMap (Coord e) N c = algebraMap _ N (O.projection e c))
    (K : T ≃ₐ[O.imageRing e] N) (t : T →ₗ[Ambient ι k] Coord e)

/-- Descend the functional along the bracket quotient and transport
it along the comparison with the normalization. -/
def transfer : N →ₗ[Coord e] Coord e where
  toFun x := t (K.symm x)
  map_add' _ _ := by rw [map_add,map_add]
  map_smul' := by
    intro c z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [Algebra.smul_def,h,map_mul,K.symm.commutes]
    change t (algebraMap _ T (algebraMap (Ambient ι k) (O.imageRing e) a) * _) = _
    rw [← IsScalarTower.algebraMap_apply (Ambient ι k) (O.imageRing e) T,
      ← Algebra.smul_def,map_smul]
    exact Algebra.smul_def a _

theorem transfer_apply (x : T) : transfer e O h K t (K x) = t x :=
  congrArg t (K.symm_apply_apply x)

theorem transfer_detects (p : O.Param)
    (hh : ∃ z : T, (O.projection e (t z)).val p ≠ 0 ∧
      ∀ f : O.imageRing e, (O.projection e (t (algebraMap _ T f * z))).val p =
        f.val p * (O.projection e (t z)).val p) :
    ∃ z : N, (O.projection e (transfer e O h K t z)).val p ≠ 0 ∧
      ∀ f : O.imageRing e, (O.projection e (transfer e O h K t (algebraMap _ N f * z))).val p =
        f.val p * (O.projection e (transfer e O h K t z)).val p := by
  obtain ⟨z,hz,hf⟩ := hh
  refine ⟨K z,?_,fun f => ?_⟩
  · rw [transfer_apply]
    exact hz
  · rw [← K.commutes f,← map_mul K,transfer_apply,transfer_apply]
    exact hf f

end
end Commuting.GlobalDual
