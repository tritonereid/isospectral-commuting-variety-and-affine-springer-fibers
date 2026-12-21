import Commuting.Chevalley
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

namespace Commuting
noncomputable section
variable {k R A V W : Type*} [Field k] [CommRing R] [CommRing A]
    [Algebra A R] [Algebra k R] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Group W] [Fintype W] {σ : W →* (R ≃+* R)}

theorem Pencil.finiteType (H : Pencil (algebraMap A R) σ k V) :
    Algebra.FiniteType A R := by
  classical
  let b := Module.finBasis k V
  let s := Finset.univ.image (fun i => H.left (b i)) ∪
    Finset.univ.image (fun i => H.right (b i))
  let U := Algebra.adjoin A (s : Set R)
  have mem (l : V →ₗ[k] R) (hl : ∀ i, l (b i) ∈ s) (v : V) : l v ∈ U := by
    rw [← b.sum_repr v]
    rw [map_sum]
    apply U.sum_mem
    intro i _
    rw [map_smul,Algebra.smul_def]
    obtain ⟨a,ha⟩ := H.scalars (b.repr v i)
    rw [← ha]
    exact U.mul_mem (U.algebraMap_mem _) (Algebra.subset_adjoin (hl i))
  refine ⟨s,eq_top_iff.mpr ?_⟩
  intro x _
  exact H.generates U.toSubring U.algebraMap_mem
    (mem H.left (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    (mem H.right (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) x

theorem Pencil.finite (H : Pencil (algebraMap A R) σ k V) : Module.Finite A R := by
  letI := H.finiteType
  letI := H.integral
  exact Algebra.IsIntegral.finite

namespace OrbitData
variable {L ι G : Type*} [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G)
    (S : Reparam P W) (restriction : P.Chevalley e S)
include restriction in
theorem finite_projection : (P.projection e).Finite := by
  letI : FiniteDimensional k L := Module.Finite.of_basis e
  letI := (P.projection e).toAlgebra
  exact Pencil.finite (A := Coord e) (P.pencil e S restriction)

include restriction in
theorem noetherian : IsNoetherianRing (P.imageRing e) := by
  letI := (P.projection e).toAlgebra
  letI : Module.Finite (Coord e) (P.imageRing e) := P.finite_projection e S restriction
  exact IsNoetherianRing.of_finite (Coord e) (P.imageRing e)
end OrbitData
end
end Commuting
