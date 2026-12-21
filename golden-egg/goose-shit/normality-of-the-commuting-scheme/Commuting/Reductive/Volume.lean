import Commuting.Reductive.Action
import Commuting.Chevalley.Affine
import Mathlib.LinearAlgebra.Determinant

/-! The invariant volume in the transpose argument. Orthogonality puts
the determinant in {1,-1}. Integrality of the affine group coordinate
algebra and the value at the identity force the value 1. -/
namespace Commuting.Flag.Adjoint
open Module LieAlgebra Reductive
noncomputable section
variable {k L G ι : Type*} [Field k]

section Linear
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : Module.End k V)

theorem det_dual : LinearMap.det f.dualMap = LinearMap.det f := by
  let e := finBasis k V
  have he : LinearMap.toMatrix e.dualBasis e.dualBasis f.dualMap =
      (LinearMap.toMatrix e e f).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply,Basis.dualBasis_repr,Matrix.transpose_apply,
      LinearMap.toMatrix_apply]
    exact e.dualBasis_apply j (f (e i))
  rw [← LinearMap.det_toMatrix e.dualBasis,he,Matrix.det_transpose,LinearMap.det_toMatrix]

theorem det_isometry (F : V ≃ₗ[k] Dual k V) (h : ∀ x y : V, F (f x) (f y) = F x y) :
    LinearMap.det f * LinearMap.det f = 1 := by
  have he : f.dualMap.comp (F.toLinearMap.comp (f.comp F.symm.toLinearMap)) =
      LinearMap.id := by
    ext x y
    change F (f (F.symm x)) (f y) = x y
    rw [h,F.apply_symm_apply]
  have hd := congrArg LinearMap.det he
  rwa [LinearMap.det_comp,LinearMap.det_conj,det_dual,LinearMap.det_id] at hd
end Linear

variable [LieRing L] [LieAlgebra k L] [Group G] {A : Adjoint k L G}
    (U : A.Affine) [Fintype ι] (e : Basis ι k L)

def mat : Matrix ι ι U.O := fun i j => U.matrixCoeff (e j) (e.coord i)

theorem matrix_at [DecidableEq ι] (g : G) :
    (U.atGroup g).toRingHom.mapMatrix (mat U e) =
      LinearMap.toMatrix e e (A.act g).toLinearEquiv.toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl

theorem det_at [DecidableEq ι] (g : G) :
    U.atGroup g (mat U e).det = LinearMap.det (A.act g).toLinearEquiv.toLinearMap := by
  change (U.atGroup g).toRingHom _ = _
  rw [RingHom.map_det,matrix_at,LinearMap.det_toMatrix]

variable [FiniteDimensional k L] [CharZero k] [IsAlgClosed k] [HasCentralRadical k L]
    (c : A.FixesCenter)

include U c in
theorem determinant (g : G) : LinearMap.det (A.act g).toLinearEquiv.toLinearMap = 1 := by
  let b := finBasis k L
  let d := (mat U b).det
  have hs : d*d = 1 := by
    apply Subtype.ext
    funext t
    change U.atGroup t (d*d) = U.atGroup t 1
    rw [map_mul,map_one,det_at]
    exact det_isometry _ (Reductive.dual k L) (preserves c t)
  have hi : (A.act 1).toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext (fun x => A.one x)
  have hv : U.atGroup 1 d = 1 := by rw [det_at,hi,LinearMap.det_id]
  have hd : d + 1 ≠ 0 := by
    intro h
    have hz := congrArg (U.atGroup 1) h
    rw [map_add,map_one,hv,map_zero] at hz
    norm_num at hz
  have h : d = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show (d-1)*(d+1) = 0 from by
    rw [mul_comm,← sq_sub_sq,sq,hs,one_pow,sub_self])).resolve_right hd)
  rw [← det_at U b]
  change U.atGroup g d = 1
  rw [h,map_one]

include U c in
theorem volume [DecidableEq ι] (g : G) (x : ι → L) :
    e.det (fun i => A.act g (x i)) = e.det x := by
  change e.det ((A.act g).toLinearEquiv.toLinearMap ∘ x) = _
  rw [Basis.det_comp,determinant U c,one_mul]

end
end Commuting.Flag.Adjoint
