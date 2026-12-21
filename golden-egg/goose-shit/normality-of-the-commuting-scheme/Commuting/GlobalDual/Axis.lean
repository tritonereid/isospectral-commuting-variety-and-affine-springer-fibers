import Commuting.GlobalDual.Bracket
import Mathlib.Algebra.Polynomial.Roots

/-! Lines through arbitrary commuting pairs. Vary the other coordinate
of a pair and use the sign making the first-order bracket equal to
the adjoint operator of the chosen coordinate. -/
namespace Commuting.GlobalDual
open Module Polynomial
noncomputable section
universe u
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] (e : Basis ι₀ k L)

def path (x y u v : L) : Ambient ι₀ k →ₐ[k] k[X] :=
  MvPolynomial.aeval (Sum.elim
    (fun i => C (e.repr x i) + X * C (e.repr u i))
    (fun i => C (e.repr y i) + X * C (e.repr v i)))

omit [Fintype ι₀] in
theorem path_eval (x y u v : L) (r : Ambient ι₀ k) (t : k) :
    (path e x y u v r).eval t = pairEval e (x + t • u) (y + t • v) r := by
  have he : (Polynomial.aeval t).comp (path e x y u v) =
      pairEval e (x + t • u) (y + t • v) := by
    ext i
    cases i <;> simp [path,pairEval] <;> exact mul_comm _ _
  rw [← he,AlgHom.comp_apply]
  rfl

omit [Fintype ι₀] in
theorem path_zero (x y u v : L) (r : Ambient ι₀ k) :
    constantCoeff (path e x y u v r) = pairEval e x y r := by
  simpa [coeff_zero_eq_eval_zero] using path_eval e x y u v r 0

theorem pair_form (x y : L) (ℓ : Dual k L) :
    pairEval e x y (dMinusOne e (form e ℓ)) = ℓ ⁅x,y⁆ := by
  have he : ∑ i, ℓ (e i) * e.repr ⁅x,y⁆ i = ℓ ⁅x,y⁆ := by
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg ℓ (e.sum_repr ⁅x,y⁆)
  rw [dMinusOne,Fintype.linearCombination_apply,map_sum,← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,map_mul,equation_eval]
  change pairEval e x y (MvPolynomial.C _) * _ = _
  simp [pairEval]

/-- The data needed by the one-variable lifting argument. -/
structure Line (φ : Ambient ι₀ k →+* k) (w : L) where
  ψ : Ambient ι₀ k →+* k[X]
  origin : ∀ r, constantCoeff (ψ r) = φ r
  bracket : ∀ ℓ, ψ (dMinusOne e (form e ℓ)) = X * C (ℓ w)

variable [Infinite k]

theorem along (x y q z : L) (hx : ⁅x,y⁆ = 0) (hq : q = x ∨ q = y) :
    Nonempty (Line e (pairEval e x y).toRingHom ⁅q,z⁆) := by
  rcases hq with rfl | rfl
  · refine ⟨(path e q y 0 z).toRingHom,path_zero e q y 0 z,fun ℓ => ?_⟩
    change path e q y 0 z _ = _
    apply Polynomial.funext
    intro t
    rw [path_eval,pair_form,smul_zero,add_zero,lie_add,hx,zero_add,lie_smul,map_smul,
      smul_eq_mul,eval_mul,eval_X,eval_C]
  · refine ⟨(path e x q (-z) 0).toRingHom,path_zero e x q (-z) 0,fun ℓ => ?_⟩
    change path e x q (-z) 0 _ = _
    apply Polynomial.funext
    intro t
    rw [path_eval,pair_form,smul_zero,add_zero,add_lie,hx,zero_add,smul_lie,neg_lie,lie_skew,
      map_smul,smul_eq_mul,eval_mul,eval_X,eval_C]

end
end Commuting.GlobalDual
