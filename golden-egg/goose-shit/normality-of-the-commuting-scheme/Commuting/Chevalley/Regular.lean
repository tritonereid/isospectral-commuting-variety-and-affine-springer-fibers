import Commuting.Chevalley.Integral
import Commuting.Chevalley
import Commuting.Flags.Finite

/-! Regular fibres of the one-element parametrization and an integral
function cutting out the nonregular locus in the parameter space. -/
namespace Commuting.Flag.Adjoint
open Module MvPolynomial LieAlgebra LieModule
noncomputable section
variable {k L G ι κ : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Group G] {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [FiniteDimensional k L]
    {A : Adjoint k L G} (D : Diagonal H)

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1300000

include D in
omit [CharZero k] in
theorem normalizes_of_regular [IsTriangularizable k H L]
    (g : G) (a b : H) (ha : Regular H a) (h : A.act g b = a) : g ∈ A.normalizer H := by
  intro x hx
  rw [← Flag.centralizer D a ha,← h,← LieEquiv.map_lie,zero_on_cartan H D b.property hx,
    equiv_zero]

include D in
omit [CharZero k] in
theorem same_orbit [IsTriangularizable k H L] (g f : G) (a b : H)
    (ha : Regular H a) (h : A.act g a = A.act f b) : ∃ w : A.W H, A.action H w b = a := by
  have he : A.act (g⁻¹*f) b = a := by rw [A.mul,← h,A.inv]
  let n : A.normalizer H := ⟨_,normalizes_of_regular D _ a b ha he⟩
  exact ⟨n,Subtype.ext he⟩

namespace Affine
variable (U : A.Affine) [Fintype ι] [Fintype κ] (e : Basis ι k L) (t : Basis κ k H)

def disc : U.ParamRing κ :=
  letI := Fintype.ofFinite (Roots H)
  ∏ α : Roots H, U.cartan t (Weight.toLinear k H L α.val)

include D in
theorem disc_integral : U.Over e t (U.disc t) := by
  letI := U.extension e t
  letI := Fintype.ofFinite (Roots H)
  exact IsIntegral.prod (R := MvPolynomial ι k) (A := U.ParamRing κ)
    (s := Finset.univ) (fun α : Roots H => U.cartan t (Weight.toLinear k H L α.val))
    (fun α _ => U.weight_integral e t D α.val)

theorem disc_regular (g : G) (a : H) : U.atParam t g a (U.disc t) ≠ 0 ↔ Regular H a := by
  letI := Fintype.ofFinite (Roots H)
  unfold disc
  simp only [map_prod,cartan_eval,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const]
  rfl

theorem disc_ne : U.disc t ≠ 0 := by
  obtain ⟨a,ha⟩ := regular_exists H
  intro he
  exact (U.disc_regular t 1 a).mpr ha (by rw [he,map_zero])

omit [FiniteDimensional k L] [CharZero k] [H.IsCartanSubalgebra] [Fintype ι] in
theorem equal_base (g f : G) (a b : H)
    (h : ∀ p, U.atParam t g a (U.base e t p) = U.atParam t f b (U.base e t p)) :
    A.act g a = A.act f b := by
  apply e.repr.injective
  ext i
  specialize h (X i)
  rwa [base_eval,base_eval,aeval_X,aeval_X] at h

omit [Fintype ι] in
theorem constant [IsTriangularizable k H L] (h : (A.orbit D).cartanRing)
    (inv : ∀ w x, h.val ((A.representatives H D).reparam.linear w x) = h.val x)
    (z : U.ParamRing κ) (hz : ∀ (g : G) (a : H), U.atParam t g a z = h.val a) :
    Descent.ConstantOn k (U.base e t).toRingHom (U.disc t) z := by
  intro j j' he hn
  obtain ⟨g,a,rfl⟩ := U.all_points t j
  obtain ⟨f,b,rfl⟩ := U.all_points t j'
  obtain ⟨w,hw⟩ := same_orbit D g f a b ((U.disc_regular _ _ _).mp hn)
    (U.equal_base e t g f a b he)
  rw [hz,hz,← hw]
  specialize inv w⁻¹ b
  change h.val (A.action H (w⁻¹)⁻¹ b) = h.val b at inv
  rwa [inv_inv] at inv
end Affine
end
end Commuting.Flag.Adjoint
