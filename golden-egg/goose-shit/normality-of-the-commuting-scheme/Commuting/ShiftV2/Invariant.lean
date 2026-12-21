import Commuting.Inner.Affine
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Degree.Units

/-! The adjoint volume. Every regular multiplicative character is constant
on the polynomial paths generating the adjoint group, hence on its closure. -/
namespace Commuting.ShiftV2
open Module Inner Polynomial
noncomputable section
universe u
variable {k L : Type u} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]

theorem character_one (χ : Inner.Aut k L →* k) (hχ : ⇑χ ∈ regular k L) (g : adjoint k L) :
    χ g.val = 1 := by
  apply sub_eq_zero.mp
  apply g.property (⇑χ - 1) (Subalgebra.sub_mem _ hχ (Subalgebra.one_mem _))
  intro a ha
  change χ a - 1 = 0
  apply sub_eq_zero.mpr
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨p,hp⟩ := Inner.polynomial x hx hχ
    obtain ⟨q,hq⟩ := Inner.polynomial x hx (inverted hχ)
    have h : p*q = 1 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul,hp,hq,← map_mul,mul_inv_cancel,map_one,eval_one]
    have e := eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit (isUnit_of_mul_eq_one _ _ h))
    rw [← path_one x hx,← hp,← map_one χ,← path_zero x hx,← hp,e,eval_C,eval_C]
  | one => exact map_one χ
  | mul a b _ _ ha hb => rw [map_mul,ha,hb,one_mul]
  | inv a _ ha => rw [← mul_one (χ a⁻¹),← ha,← map_mul,inv_mul_cancel,map_one,ha]

variable [FiniteDimensional k L]

def detCharacter : Inner.Aut k L →* k where
  toFun g := LinearMap.det g.act.toLinearEquiv.toLinearMap
  map_one' := LinearMap.det_id
  map_mul' g h := LinearMap.det_comp g.act.toLinearEquiv.toLinearMap h.act.toLinearEquiv.toLinearMap

theorem ad_det (g : adjoint k L) :
    LinearMap.det ((Ad k L).act g).toLinearEquiv.toLinearMap = 1 := by
  classical
  apply character_one detCharacter _ g
  let b := finBasis k L
  let A := universal k L
  let X := Matrix.of fun i j => Inner.coeff A false (b j) (b.coord i)
  have e : ⇑(detCharacter (k := k) (L := L)) = X.det.val := by
    funext a
    change LinearMap.det a.act.toLinearEquiv.toLinearMap = (ev A a).toRingHom X.det
    rw [← LinearMap.det_toMatrix b,RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [e]
  exact X.det.property

end
end Commuting.ShiftV2
