import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.LinearAlgebra.BilinearMap

/-! Bilinear products on a module that is cyclic on a principal open.
If the defining element acts injectively, commutativity and
associativity follow by checking the identities on one generator. -/
namespace Commuting.FibreModel
noncomputable section
universe u v

/-- Candidate multiplication, with no associativity or commutativity
assumed. This can be obtained from a Čech cup product. -/
structure Product (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] where
  mul : M →ₗ[R] M →ₗ[R] M
  unit : M
  left : ∀ x, mul unit x = x
  right : ∀ x, mul x unit = x

/-- A section generating on D(d), with no d-torsion. -/
structure Generator (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (d : R) where
  regular : IsSMulRegular M d
  val : M
  spans : ∀ x : M, ∃ (n : ℕ) (r : R), d^n • x = r • val

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    {d : R} (p : Product R M) (v : Generator R M d)

theorem Generator.check (f g : M →ₗ[R] M) (h : f v.val = g v.val) (x : M) :
    f x = g x := by
  obtain ⟨n,r,hr⟩ := v.spans x
  apply IsSMulRegular.pow n v.regular
  dsimp only
  rw [← f.map_smul,← g.map_smul,hr,map_smul,map_smul,h]

namespace Product

include v

theorem comm (x y : M) : p.mul x y = p.mul y x := by
  apply v.check (p.mul.flip y) (p.mul y) _ x
  apply v.check (p.mul v.val) (p.mul.flip v.val) _ y
  rfl

theorem assoc (x y z : M) : p.mul (p.mul x y) z = p.mul x (p.mul y z) := by
  apply v.check ((p.mul.flip z).comp (p.mul.flip y)) (p.mul.flip (p.mul y z)) _ x
  apply v.check ((p.mul.flip z).comp (p.mul v.val)) ((p.mul v.val).comp (p.mul.flip z)) _ y
  apply v.check (p.mul (p.mul v.val v.val)) ((p.mul v.val).comp (p.mul v.val)) _ z
  exact p.comm v _ _

def ring : CommRing M where
  __ := inferInstanceAs (AddCommGroup M)
  one := p.unit
  mul x y := p.mul x y
  one_mul := p.left
  mul_one := p.right
  mul_assoc := p.assoc v
  mul_comm := p.comm v
  zero_mul x := (p.mul.flip x).map_zero
  mul_zero x := (p.mul x).map_zero
  left_distrib x y z := (p.mul x).map_add y z
  right_distrib x y z := (p.mul.flip z).map_add x y

def algebra : letI := p.ring v; Algebra R M := by
  letI := p.ring v
  exact Algebra.ofModule
    (fun r x y => (p.mul.flip y).map_smul r x)
    (fun r x y => (p.mul x).map_smul r y)

theorem algebraMap_apply (r : R) :
    letI := p.ring v
    letI := p.algebra v
    algebraMap R M r = r • p.unit := rfl

end Product
end
end Commuting.FibreModel
