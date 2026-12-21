import Commuting.GiPush
import Commuting.PolynomialCM

/-! Noether normalization of the support using functions of x and y
alone. This is available before one knows whether the commuting scheme
is reduced or whether the projection to it is schematically dominant. -/
namespace Commuting.Ginzburg.Parameter
open MvPolynomial
noncomputable section
variable {k A R : Type*} [Field k] [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    [Nontrivial R] [Algebra.FiniteType k A]

theorem finite_parameters (f : A →ₐ[k] R) (hf : f.Finite) :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] A),
      Function.Injective (f.comp g) ∧ (f.comp g).Finite := by
  letI := Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨n,h,hi,hf'⟩ := exists_finite_inj_algHom_of_fg k f.range
  choose a ha using fun i : Fin n => f.rangeRestrict_surjective (h (X i))
  let g : MvPolynomial (Fin n) k →ₐ[k] A := aeval a
  have he : f.comp g = f.range.val.comp h := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,show g (X i) = a i from aeval_X _ _]
    exact congrArg Subtype.val (ha i)
  have fin : f.range.val.Finite :=
    AlgHom.Finite.of_comp_finite (f := f.rangeRestrict) (g := f.range.val) hf
  refine ⟨n,g,?_⟩
  rw [he]
  exact ⟨Subtype.val_injective.comp hi,fin.comp hf'⟩

end
end Commuting.Ginzburg.Parameter

namespace Commuting.OrbitData
noncomputable section
variable {k L G ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι]
    (e : Module.Basis ι k L) (P : OrbitData k L G)

def ambientProjection : Ambient ι k →ₐ[k] P.imageRing e where
  __ := (P.projection e).comp (Ideal.Quotient.mk _)
  commutes' c := P.projection_constant e c

structure Parameters where
  n : ℕ
  map : MvPolynomial (Fin n) k →ₐ[k] Ambient ι k
  injective : Function.Injective ((P.ambientProjection e).comp map)
  finite : ((P.ambientProjection e).comp map).Finite

variable [IsDomain (P.imageRing e)] {W : Type*} [Group W] [Fintype W]
    (S : P.Reparam W) (restriction : P.Chevalley e S)

include restriction in
theorem exists_parameters : Nonempty (P.Parameters e) := by
  have fin : (P.ambientProjection e).Finite :=
    (P.finite_projection e S restriction).comp
      (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  obtain ⟨n,g,hi,hf⟩ := Ginzburg.Parameter.finite_parameters _ fin
  exact ⟨⟨n,g,hi,hf⟩⟩

def parameters : P.Parameters e := Classical.choice (P.exists_parameters e S restriction)

namespace Parameters
variable {e P} (q : P.Parameters e)
abbrev Ring := MvPolynomial (Fin q.n) k

omit [IsDomain (P.imageRing e)] in
theorem cm [IsAlgClosed k] : CohenMacaulay q.Ring := polynomialCM

def ambient : Algebra q.Ring (Ambient ι k) := q.map.toRingHom.toAlgebra
def support : Algebra q.Ring (P.imageRing e) :=
  ((P.ambientProjection e).comp q.map).toRingHom.toAlgebra

omit [IsDomain (P.imageRing e)] in
theorem finite_support : letI := q.support; Module.Finite q.Ring (P.imageRing e) := q.finite

end Parameters
end
end Commuting.OrbitData
