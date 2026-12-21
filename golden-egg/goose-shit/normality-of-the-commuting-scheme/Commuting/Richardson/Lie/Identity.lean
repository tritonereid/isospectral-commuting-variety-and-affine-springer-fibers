import Commuting.Richardson.Lie.Form

/-! The matrix formula for the trace form after arbitrary scalar extension. -/
namespace Commuting.Richardson
open Module LieModule MvPolynomial LieAlgebra
noncomputable section
variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] (e : Basis ι k L)

theorem trace_repr (x y : L) :
    (mat e (e.equivFun x) * mat e (e.equivFun y)).trace = traceForm k L L x y := by
  rw [mat_repr,mat_repr,← LinearMap.toMatrix_mul,← LinearMap.trace_eq_matrix_trace]
  rfl

variable {R : Type*} [CommRing R] [Algebra k R]

omit [DecidableEq ι] in
theorem eval_gram (F : LinearMap.BilinForm k L) (x y : ι → R) :
    aeval (Sum.elim x y) (dualVec e F (firstX ι k) ⬝ᵥ secondX ι k) = dualVec e F x ⬝ᵥ y := by
  let φ : Ambient ι k →ₐ[k] R := aeval (Sum.elim x y)
  change φ.toRingHom _ = _
  rw [RingHom.map_dotProduct]
  change (φ ∘ dualVec e F (firstX ι k)) ⬝ᵥ (φ ∘ secondX ι k) = _
  rw [map_dualVec,pair_first,pair_second]

theorem eval_trace (x y : ι → R) :
    aeval (Sum.elim x y) ((mat e (firstX ι k) * mat e (secondX ι k)).trace) =
      (mat e x * mat e y).trace := by
  let φ : Ambient ι k →ₐ[k] R := aeval (Sum.elim x y)
  change φ.toRingHom _ = _
  rw [AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,map_mul,specialize_mat,specialize_mat,
    pair_first,pair_second]

theorem trace_dot [Infinite k] (x y : ι → R) :
    dualVec e (traceForm k L L) x ⬝ᵥ y = (mat e x * mat e y).trace := by
  have he : dualVec e (traceForm k L L) (firstX ι k) ⬝ᵥ secondX ι k =
      (mat e (firstX ι k) * mat e (secondX ι k)).trace := by
    apply pairs_ext e
    intro u v
    unfold pairEval
    rw [eval_gram,eval_trace]
    exact (dot_repr e _ u v).trans (trace_repr e u v).symm
  rw [← eval_gram,he,eval_trace]

omit [DecidableEq ι] in
theorem dual_sub (F G : LinearMap.BilinForm k L) (x : ι → R) :
    dualVec e (F-G) x = dualVec e F x - dualVec e G x := by
  funext i
  simp only [dualVec_apply,LinearMap.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib,
    Pi.sub_apply]
end
end Commuting.Richardson
