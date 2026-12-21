import Commuting.GlobalDual.Wedge
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Computation of the bracket on lines through (x,0). -/
namespace Commuting.GlobalDual
open Module Polynomial
noncomputable section
universe u
variable {k L ι₀ : Type u} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι₀] (e : Basis ι₀ k L)

def line (x y : L) : Ambient ι₀ k →ₐ[k] k[X] :=
  MvPolynomial.aeval (Sum.elim (fun i => C (e.repr x i))
    (fun i => C (e.repr y i) * X))

omit [Fintype ι₀] in
theorem line_zero (x y : L) (r : Ambient ι₀ k) :
    constantCoeff (line e x y r) = pairEval e x 0 r := by
  have he : constantCoeff.comp (line e x y).toRingHom = (pairEval e x 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change constantCoeff (line e x y (MvPolynomial.C c)) = pairEval e x 0 (MvPolynomial.C c)
      simp [line,pairEval]
    · intro i
      change constantCoeff (line e x y (MvPolynomial.X i)) = pairEval e x 0 (MvPolynomial.X i)
      cases i <;> simp [line,pairEval]
  exact DFunLike.congr_fun he r

theorem line_equation (x y : L) (i : ι₀) :
    line e x y (equation e i) = C (e.repr ⁅x,y⁆ i) * X := by
  rw [← equation_eval]
  simp only [line,equation,pairEval,map_sum,map_mul,MvPolynomial.aeval_X,
    MvPolynomial.aeval_C,Sum.elim_inl,Sum.elim_inr,Finset.sum_mul,mul_assoc]
  rfl

theorem line_form (x y : L) (ℓ : Dual k L) :
    line e x y (dMinusOne e (form e ℓ)) = X * C (ℓ ⁅x,y⁆) := by
  have he : ∑ i, ℓ (e i) * e.repr ⁅x,y⁆ i = ℓ ⁅x,y⁆ := by
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg ℓ (e.sum_repr ⁅x,y⁆)
  rw [dMinusOne,Fintype.linearCombination_apply,map_sum,← he,map_sum,mul_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,map_mul,line_equation,map_mul,mul_assoc]
  change line e x y (MvPolynomial.C _) * _ = _
  rw [line,MvPolynomial.aeval_C]
  rfl

theorem form_boundary (ℓ : Dual k L) :
    dMinusOne e (form e ℓ) ∈ bracketIdeal e := by
  rw [← boundaries]
  exact LinearMap.mem_range_self _ _

end
end Commuting.GlobalDual
