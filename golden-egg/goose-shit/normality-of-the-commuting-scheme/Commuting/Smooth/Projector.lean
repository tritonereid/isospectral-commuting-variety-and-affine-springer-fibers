import Commuting.Smooth.Discriminant

/-! A universal endomorphism Q with (ad x)Q = 0 and
Q = D·id modulo right multiples of ad x. Here D is the coefficient at the
generic order of vanishing of the adjoint characteristic polynomial.
After inverting D, Q/D is a projector onto the centralizer. -/
namespace Commuting.Regular
open Module LieAlgebra Matrix
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L) [FiniteDimensional k L]

section Polynomial
variable [Infinite k]

def Q := Polynomial.aeval (Flag.universal e) (residual e)
def correction := Polynomial.aeval (Flag.universal e) (residual e).divX

theorem Q_power : (Flag.universal e) ^ LieAlgebra.rank k L * Q e = 0 := by
  have h : Polynomial.aeval (Flag.universal e) (Flag.equation e) = 0 :=
    Matrix.aeval_self_charpoly _
  rwa [factor,map_mul,map_pow,Polynomial.aeval_X] at h

theorem Q_eq : Q e = correction e * Flag.universal e + disc e • (1 : Matrix ι ι (Base ι k)) := by
  have he := congrArg (Polynomial.aeval (Flag.universal e))
    (Polynomial.divX_mul_X_add (residual e))
  rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,residual_zero,Algebra.algebraMap_eq_smul_one] at he
  exact he.symm

end Polynomial
variable [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]

theorem remove_power (x : L) (hx : LieAlgebra.IsRegular k x) (B : Matrix ι ι k)
    {n : ℕ} (h : LinearMap.toMatrix e e (ad k L x) ^ n * B = 0) :
    LinearMap.toMatrix e e (ad k L x) * B = 0 := by
  rw [LinearMap.toMatrix_pow] at h
  ext i j
  obtain ⟨y,hy⟩ := e.equivFun.surjective (fun i => B i j)
  have hy' : ⇑(e.repr y) = (fun i => B i j) := hy
  have hz : ((ad k L x)^n) y = 0 := by
    apply e.equivFun.injective
    rw [map_zero]
    change ⇑(e.repr _) = _
    rw [← LinearMap.toMatrix_mulVec_repr e,hy']
    exact funext fun i => congrFun (congrFun h i) j
  change (LinearMap.toMatrix e e (ad k L x) *ᵥ (fun i => B i j)) i = 0
  rw [← hy',LinearMap.toMatrix_mulVec_repr,ad_apply,power_kill hx hz,map_zero]
  rfl

theorem Q_killed : Flag.universal e * Q e = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply]
  apply test e
  intro x hx
  let v := (MvPolynomial.aeval (e.equivFun x) : Base ι k →ₐ[k] k).toRingHom
  have he : v.mapMatrix (Flag.universal e) = LinearMap.toMatrix e e (ad k L x) := Flag.matrix_eval e x
  have h := congrArg v.mapMatrix (Q_power e)
  rw [map_mul,map_pow,he,map_zero] at h
  change v.mapMatrix (Flag.universal e * Q e) i j = 0
  rw [map_mul,he,remove_power e x hx _ h]; rfl

end
end Commuting.Regular
