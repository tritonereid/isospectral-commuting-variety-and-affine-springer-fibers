import Commuting.Chevalley.Regular
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! One-element Chevalley restriction, proved by descent over the polynomial
ring on the Lie algebra. The argument first treats any action with integral
Cartan linear coordinates and then proves the condition for killing Lie algebras. -/
namespace Commuting.Flag.Adjoint.Affine
open Module MvPolynomial LieAlgebra LieModule
noncomputable section
variable {k L G ι κ : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [Group G] {H : LieSubalgebra k L} [H.IsCartanSubalgebra] [FiniteDimensional k L]
    {A : Adjoint k L G} (U : A.Affine)
    [Fintype ι] [Fintype κ] (e : Basis ι k L) (t : Basis κ k H)
    (D : Diagonal H) (lin : ∀ l : Dual k H, U.Over e t (U.cartan t l))

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

include lin in
omit [CharZero k] [Fintype ι] in
theorem lift_cartan (h : (A.orbit D).cartanRing) :
    ∃ z : U.ParamRing κ, U.Over e t z ∧ ∀ (g : G) (a : H), U.atParam t g a z = h.val a := by
  letI := U.extension e t
  letI := U.tower e t
  obtain ⟨h,hh⟩ := h
  change ∃ z : U.ParamRing κ, IsIntegral (MvPolynomial ι k) z ∧
    ∀ (g : G) (a : H), U.atParam t g a z = h a
  induction hh using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l,rfl⟩ := hf
    exact ⟨U.cartan t l,lin l,fun g a => U.cartan_eval t g a l⟩
  | algebraMap c =>
    refine ⟨algebraMap k _ c,?_,fun g a => (U.atParam t g a).commutes c⟩
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial ι k) (U.ParamRing κ)]
    exact isIntegral_algebraMap
  | add f f' _ _ hf hf' =>
    obtain ⟨x,hx,ex⟩ := hf
    obtain ⟨y,hy,ey⟩ := hf'
    exact ⟨x+y,IsIntegral.add (R := MvPolynomial ι k) (A := U.ParamRing κ) (x := x) (y := y) hx hy,fun g a => by rw [map_add,ex,ey]; rfl⟩
  | mul f f' _ _ hf hf' =>
    obtain ⟨x,hx,ex⟩ := hf
    obtain ⟨y,hy,ey⟩ := hf'
    exact ⟨x*y,IsIntegral.mul (R := MvPolynomial ι k) (A := U.ParamRing κ) (x := x) (y := y) hx hy,fun g a => by rw [map_mul,ex,ey]; rfl⟩

variable [IsAlgClosed k] (E : A.Integrates)

include E lin in
theorem restriction : (A.orbit D).Chevalley e (A.representatives H D).reparam := by
  classical
  intro h inv
  letI := U.extension e t
  letI := U.tower e t
  obtain ⟨z,hz,he⟩ := U.lift_cartan e t D lin h
  have hj : Function.Injective (algebraMap (MvPolynomial ι k) (U.ParamRing κ)) := U.dominant e t D E
  have hU : IsDomain (U.ParamRing κ) := NoZeroDivisors.to_isDomain (MvPolynomial κ U.O)
  obtain ⟨p,hp⟩ := @Descent.descend (MvPolynomial ι k) (U.ParamRing κ)
    (inferInstanceAs (CommRing (MvPolynomial ι k))) (inferInstanceAs (CommRing (U.ParamRing κ)))
    (U.extension e t) inferInstance hj hU k inferInstance inferInstance inferInstance
    (inferInstanceAs (Algebra k (U.ParamRing κ))) (U.param_finite)
    (inferInstanceAs (Algebra k (MvPolynomial ι k))) (U.tower e t) inferInstance z (U.disc t) hz (U.disc_integral D e t)
    (U.disc_ne t) (U.constant D e t h inv z he)
  change U.base e t p = z at hp
  refine ⟨p,fun g a => ?_⟩
  change aeval (⇑(e.repr (A.act g a))) p = _
  rw [← U.base_eval e t,hp,he]

include U E in
theorem chevalley [IsKilling k L] : (A.orbit (killing_diagonal H)).Chevalley e
    (A.representatives H (killing_diagonal H)).reparam := by
  let t := finBasis k H
  exact U.restriction e t _ (U.linear_integral e t) E

end
end Commuting.Flag.Adjoint.Affine
